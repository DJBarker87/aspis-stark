//! Proving from an AIR description (`crates/aspis-stark-air/AIR-FORMAT.md`).
//!
//! * [`AirEvaluator`] is the constraint evaluator of a registered description: it calls the
//!   verifier-side interpreter `aspis_stark_air::evaluate` on the same bytes, so the summand
//!   of the prover's sumcheck and the verifier's terminal check are one function.
//! * [`RowMachine`] runs the program on one Boolean row with the trace values of that row.
//!   It reports the constraint values and sum terms of the row (to locate a failing row),
//!   and in helper mode it solves every `LOGUP` instruction for the value of its helper
//!   column `h_j` on that row. The `POS2` and `LOGUP` macro-instructions are evaluated by
//!   the interpreter's own `poseidon::pos2` and `logup::logup`.
//! * [`build_helpers`] produces the extension columns that `LOGUP` needs from the base trace
//!   and the challenges drawn before the C2 root.

use crate::poly::lift;
use crate::F;
use aspis_stark::{Config, ConstraintEvaluator, EvalError};
use aspis_stark_air::air::table_view;
use aspis_stark_air::builder::{Desc, Instr};
use aspis_stark_air::logup::logup;
use aspis_stark_air::poseidon::{pos2, Pos2In, PoseidonParams};
use aspis_stark_air::{Air, Outputs};
use solmath_fields::quintic::pack_base4;

/// Concatenation of the public-input pieces (AIR-FORMAT.md section 2: one buffer).
pub fn concat(public: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in public {
        out.extend_from_slice(p);
    }
    out
}

/// The constraint evaluator of a description, for the prover and the verifier alike.
#[derive(Clone, Copy)]
pub struct AirEvaluator<'a> {
    pub air: Air<'a>,
}

impl<'a> ConstraintEvaluator for AirEvaluator<'a> {
    fn evaluate(&self, _cfg: &Config, public: &[&[u8]], claims: &[F], point: &[F], challenges: &[F]) -> Result<F, EvalError> {
        let buf;
        let pubs: &[u8] = if public.len() == 1 {
            public[0]
        } else {
            buf = concat(public);
            &buf
        };
        aspis_stark_air::evaluate(&self.air, pubs, claims, point, challenges).map_err(|_| EvalError)
    }
}

/// Values of every column at the openings of Boolean row `r`, opening-major.
pub fn row_claims(desc: &Desc, cols: &[Vec<F>], r: usize) -> Vec<F> {
    let rows = 1usize << desc.log_rows;
    let mut out = Vec::with_capacity(desc.openings.len() * cols.len());
    for o in &desc.openings {
        let rr = match o.kind {
            0 => r,
            1 => (r + 1) % rows,
            _ => r ^ o.param as usize,
        };
        for c in cols {
            out.push(c[rr]);
        }
    }
    out
}

/// The Boolean point of row `r` (`x[0]` the most significant bit).
pub fn bits_point(r: usize, n: usize) -> Vec<F> {
    (0..n).map(|j| if (r >> (n - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO }).collect()
}

fn rd_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

const PUB_REF: u32 = 0x8000_0000;

/// Program execution on one Boolean row.
pub struct RowMachine<'a> {
    pub desc: &'a Desc,
    pub air: Air<'a>,
    pub publics: &'a [u8],
    /// Offsets of the public inputs in the buffer.
    pub_at: Vec<usize>,
}

/// Helper-column values found on one row: `(column, value)`.
pub type HelperValues = Vec<(usize, F)>;

impl<'a> RowMachine<'a> {
    pub fn new(desc: &'a Desc, air: Air<'a>, publics: &'a [u8]) -> RowMachine<'a> {
        let mut pub_at = Vec::with_capacity(desc.pub_types.len());
        let mut at = 0usize;
        for t in &desc.pub_types {
            pub_at.push(at);
            at += if *t == 2 { 20 } else { 4 };
        }
        RowMachine { desc, air, publics, pub_at }
    }

    fn pub_f(&self, p: usize) -> F {
        let at = self.pub_at[p];
        if self.desc.pub_types[p] == 2 {
            F([
                rd_u32(self.publics, at),
                rd_u32(self.publics, at + 4),
                rd_u32(self.publics, at + 8),
                rd_u32(self.publics, at + 12),
                rd_u32(self.publics, at + 16),
            ])
        } else {
            lift(rd_u32(self.publics, at))
        }
    }

    fn pub_raw(&self, p: usize) -> u32 {
        rd_u32(self.publics, self.pub_at[p])
    }

    fn scalar(&self, sr: u32) -> u32 {
        if sr < PUB_REF {
            sr
        } else {
            self.pub_raw((sr - PUB_REF) as usize)
        }
    }

    fn block_scalar(&self, br: u32, i: usize) -> u32 {
        if br < PUB_REF {
            self.desc.consts[br as usize + i]
        } else {
            self.pub_raw((br - PUB_REF) as usize + i)
        }
    }

    fn gate_open(&self, gate: u8, gp: u16) -> bool {
        match gate {
            0 => true,
            1 => self.pub_raw(gp as usize) == 1,
            _ => self.pub_raw(gp as usize) != 1,
        }
    }

    /// Runs the program. With `helpers`, each `LOGUP` is solved for its `h_j` (the value
    /// that makes its output vanish), the solution is written into the `h_j` register and
    /// reported for the column the register was loaded from.
    pub fn run(&self, claims: &[F], point: &[F], ch: &[F], mut helpers: Option<&mut HelperValues>) -> Outputs {
        let desc = self.desc;
        let n = desc.log_rows as usize;
        let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
        let mut regs = vec![F::ZERO; desc.n_regs as usize];
        regs[1] = F::ONE;
        // Column loaded into a register at the identity opening, if any.
        let mut src: Vec<Option<usize>> = vec![None; desc.n_regs as usize];
        let mut out = Outputs { constraints: Vec::new(), sums: Vec::new() };
        for ins in &desc.program {
            match ins {
                Instr::Add { d, a, b } => {
                    regs[*d as usize] = regs[*a as usize].add(regs[*b as usize]);
                    src[*d as usize] = None;
                }
                Instr::Sub { d, a, b } => {
                    regs[*d as usize] = regs[*a as usize].sub(regs[*b as usize]);
                    src[*d as usize] = None;
                }
                Instr::Mul { d, a, b } => {
                    regs[*d as usize] = regs[*a as usize].mul(regs[*b as usize]);
                    src[*d as usize] = None;
                }
                Instr::Sqr { d, a } => {
                    regs[*d as usize] = regs[*a as usize].square();
                    src[*d as usize] = None;
                }
                Instr::MulC { d, a, k } => {
                    regs[*d as usize] = regs[*a as usize].mul(lift(*k));
                    src[*d as usize] = None;
                }
                Instr::AddC { d, a, k } => {
                    regs[*d as usize] = regs[*a as usize].add(lift(*k));
                    src[*d as usize] = None;
                }
                Instr::Fma { d, a, b, c } => {
                    regs[*d as usize] = regs[*a as usize].mul(regs[*b as usize]).add(regs[*c as usize]);
                    src[*d as usize] = None;
                }
                Instr::SqSub { d, a } => {
                    let x = regs[*a as usize];
                    regs[*d as usize] = x.square().sub(x);
                    src[*d as usize] = None;
                }
                Instr::Pack4 { d, v } => {
                    let vv = v.map(|r| regs[r as usize]);
                    regs[*d as usize] = pack_base4(&vv);
                    src[*d as usize] = None;
                }
                Instr::Pma { d, acc, s, v } => {
                    let vv = v.map(|r| regs[r as usize]);
                    regs[*d as usize] = regs[*acc as usize].add(regs[*s as usize].mul(pack_base4(&vv)));
                    src[*d as usize] = None;
                }
                Instr::Sum { d, r } => {
                    let mut acc = F::ZERO;
                    for x in r {
                        acc = acc.add(regs[*x as usize]);
                    }
                    regs[*d as usize] = acc;
                    src[*d as usize] = None;
                }
                Instr::Linc { d, t } => {
                    let mut acc = F::ZERO;
                    for (r, sr) in t {
                        acc = acc.add(regs[*r as usize].mul(lift(self.scalar(*sr))));
                    }
                    regs[*d as usize] = acc;
                    src[*d as usize] = None;
                }
                Instr::LdCol { d, col, open } => {
                    regs[*d as usize] = claims[*open as usize * ncols + *col as usize];
                    src[*d as usize] = if *open == 0 { Some(*col as usize) } else { None };
                }
                Instr::LdCols { d, col, m, open } => {
                    for i in 0..*m as usize {
                        regs[*d as usize + i] = claims[*open as usize * ncols + *col as usize + i];
                        src[*d as usize + i] = if *open == 0 { Some(*col as usize + i) } else { None };
                    }
                }
                Instr::LdPub { d, p } => {
                    regs[*d as usize] = self.pub_f(*p as usize);
                    src[*d as usize] = None;
                }
                Instr::LdCh { d, i } => {
                    regs[*d as usize] = ch[*i as usize];
                    src[*d as usize] = None;
                }
                Instr::LdChs { d, i, m } => {
                    for t in 0..*m as usize {
                        regs[*d as usize + t] = ch[*i as usize + t];
                        src[*d as usize + t] = None;
                    }
                }
                Instr::LdK { d, k } => {
                    regs[*d as usize] = lift(*k);
                    src[*d as usize] = None;
                }
                Instr::MulP { d, a, p } => {
                    regs[*d as usize] = regs[*a as usize].mul(lift(self.pub_raw(*p as usize)));
                    src[*d as usize] = None;
                }
                Instr::Sel { d, p, a, b } => {
                    regs[*d as usize] = if self.pub_raw(*p as usize) == 1 { regs[*a as usize] } else { regs[*b as usize] };
                    src[*d as usize] = None;
                }
                Instr::Emit { a } => out.constraints.push(regs[*a as usize]),
                Instr::EmitSum { a } => out.sums.push(regs[*a as usize]),
                Instr::SelProd { d, first, len } => {
                    let (first, len) = (*first as usize, *len as usize);
                    for i in 0..(1usize << len) {
                        let mut acc = F::ONE;
                        for j in 0..len {
                            let x = point[first + j];
                            acc = acc.mul(if (i >> (len - 1 - j)) & 1 == 1 { x } else { F::ONE.sub(x) });
                        }
                        regs[*d as usize + i] = acc;
                        src[*d as usize + i] = None;
                    }
                }
                Instr::RowSel { d, row } => {
                    let mut acc = F::ONE;
                    for j in 0..n {
                        let x = point[j];
                        acc = acc.mul(if (*row >> (n - 1 - j)) & 1 == 1 { x } else { F::ONE.sub(x) });
                    }
                    regs[*d as usize] = acc;
                    src[*d as usize] = None;
                }
                Instr::SelSum { d, set, hi, lo } => {
                    let rs = &desc.rowsets[*set as usize];
                    let mut acc = F::ZERO;
                    for g in &rs.groups {
                        let mut hs = F::ZERO;
                        for h in &g.hi {
                            hs = hs.add(regs[*hi as usize + *h as usize]);
                        }
                        let mut ls = F::ZERO;
                        for l in &g.lo {
                            ls = ls.add(regs[*lo as usize + *l as usize]);
                        }
                        acc = acc.add(hs.mul(ls));
                    }
                    regs[*d as usize] = acc;
                    src[*d as usize] = None;
                }
                Instr::Dots { d, k, flags, t } => {
                    let k = *k as usize;
                    let mut acc = vec![F::ZERO; k + 1];
                    for term in t {
                        if !self.gate_open(term.gate, term.gate_pub) {
                            continue;
                        }
                        let x = regs[term.src as usize];
                        for i in 0..k {
                            acc[i] = acc[i].add(x.mul(lift(self.block_scalar(term.br, i))));
                        }
                        acc[k] = acc[k].add(x);
                    }
                    let m = if *flags == 1 { k + 1 } else { k };
                    for i in 0..m {
                        regs[*d as usize + i] = acc[i];
                        src[*d as usize + i] = None;
                    }
                }
                Instr::Pos2 { d, z, s, x, u, blk, loc, rate } => {
                    let blockf = |b: u16, m: usize| -> Vec<F> { (0..m).map(|i| regs[b as usize + i]).collect() };
                    let inp = Pos2In {
                        z: blockf(*z, 24).try_into().unwrap(),
                        s: blockf(*s, 24).try_into().unwrap(),
                        x: blockf(*x, 24).try_into().unwrap(),
                        u: blockf(*u, 3).try_into().unwrap(),
                        blk: regs[*blk as usize],
                        loc: blockf(*loc, 16).try_into().unwrap(),
                    };
                    let pp = PoseidonParams { b: self.air.bytes, at: self.air.poseidon_at };
                    let r = pos2(&inp, *rate as usize, &pp);
                    for i in 0..7 {
                        regs[*d as usize + i] = r[i];
                        src[*d as usize + i] = None;
                    }
                }
                Instr::LogUp { d, tbl, z, hi, lo, act, lch } => {
                    let t = table_view(self.air.bytes, self.air.table_at[*tbl as usize]).expect("validated table");
                    let nl = t.nl as usize;
                    let zv: Vec<F> = (0..t.n_lanes as usize).map(|i| regs[*z as usize + i]).collect();
                    let hv: Vec<F> = (0..1usize << (n - nl)).map(|i| regs[*hi as usize + i]).collect();
                    let lv: Vec<F> = (0..1usize << nl).map(|i| regs[*lo as usize + i]).collect();
                    let a = regs[*act as usize];
                    let k = lch.len();
                    if let Some(hvals) = helpers.as_deref_mut() {
                        // Output is affine in h_j: solve B + A h = 0.
                        let mk = |hval: F| -> Vec<[F; 3]> {
                            lch.iter().map(|(l, c, _)| [regs[*l as usize], regs[*c as usize], hval]).collect()
                        };
                        let mut o0 = vec![F::ZERO; k];
                        let mut o1 = vec![F::ZERO; k];
                        logup(self.air.bytes, &t, &zv, &hv, &lv, a, &mk(F::ZERO), self.publics, &mut o0);
                        logup(self.air.bytes, &t, &zv, &hv, &lv, a, &mk(F::ONE), self.publics, &mut o1);
                        for j in 0..k {
                            let slope = o1[j].sub(o0[j]);
                            let h = match slope.try_inv() {
                                Some(inv) => F::ZERO.sub(o0[j]).mul(inv),
                                None => F::ZERO,
                            };
                            let hr = lch[j].2 as usize;
                            regs[hr] = h;
                            if let Some(col) = src[hr] {
                                hvals.push((col, h));
                            }
                        }
                    }
                    let l3: Vec<[F; 3]> =
                        lch.iter().map(|(l, c, h)| [regs[*l as usize], regs[*c as usize], regs[*h as usize]]).collect();
                    let mut o = vec![F::ZERO; k];
                    logup(self.air.bytes, &t, &zv, &hv, &lv, a, &l3, self.publics, &mut o);
                    for j in 0..k {
                        regs[*d as usize + j] = o[j];
                        src[*d as usize + j] = None;
                    }
                }
            }
        }
        out
    }
}

/// Columns of the `h_j` registers of every `LOGUP` (the helper columns), in program order.
pub fn helper_columns(desc: &Desc) -> Vec<usize> {
    let mut src: Vec<Option<usize>> = vec![None; desc.n_regs as usize];
    let mut out = Vec::new();
    for ins in &desc.program {
        match ins {
            Instr::LdCol { d, col, open } => src[*d as usize] = if *open == 0 { Some(*col as usize) } else { None },
            Instr::LdCols { d, col, m, open } => {
                for i in 0..*m as usize {
                    src[*d as usize + i] = if *open == 0 { Some(*col as usize + i) } else { None };
                }
            }
            Instr::LogUp { lch, .. } => {
                for (_, _, h) in lch {
                    if let Some(c) = src[*h as usize] {
                        if !out.contains(&c) {
                            out.push(c);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Builds the C2 columns (claim columns `base .. base + c2`): helper columns from the
/// `LOGUP` solutions, every other C2 column zero. `known` holds the base columns and the C1
/// extension columns as rows over F in claim order with the C2 columns absent; `ch` holds
/// the challenges drawn so far followed by zeros.
pub fn build_helpers(
    desc: &Desc,
    air: Air<'_>,
    publics: &[u8],
    base: &[Vec<F>],
    c1_ext: &[Vec<F>],
    n_c2: usize,
    ch: &[F],
) -> Vec<Vec<F>> {
    let n = desc.log_rows as usize;
    let rows = 1usize << n;
    let mut cols: Vec<Vec<F>> = base.to_vec();
    for _ in 0..n_c2 {
        cols.push(vec![F::ZERO; rows]);
    }
    cols.extend(c1_ext.iter().cloned());
    let nb = base.len();
    let m = RowMachine::new(desc, air, publics);
    let found: Vec<HelperValues> = crate::poly::par_ranges(rows, |lo, hi| {
        let mut out = Vec::with_capacity(hi - lo);
        for r in lo..hi {
            let claims = row_claims(desc, &cols, r);
            let mut hv = HelperValues::new();
            m.run(&claims, &bits_point(r, n), ch, Some(&mut hv));
            out.push(hv);
        }
        out
    })
    .into_iter()
    .flatten()
    .collect();
    let mut c2: Vec<Vec<F>> = (0..n_c2).map(|_| vec![F::ZERO; rows]).collect();
    for (r, hv) in found.iter().enumerate() {
        for (col, v) in hv {
            if *col >= nb && *col < nb + n_c2 {
                c2[*col - nb][r] = *v;
            }
        }
    }
    c2
}

/// First failing `(row, constraint index)` of a complete trace, or `None` if every
/// constraint vanishes on every row and the sum terms add up to zero.
pub fn check_rows(desc: &Desc, air: Air<'_>, publics: &[u8], cols: &[Vec<F>], ch: &[F]) -> Result<(), (usize, usize)> {
    let n = desc.log_rows as usize;
    let m = RowMachine::new(desc, air, publics);
    let mut sums = F::ZERO;
    for r in 0..(1usize << n) {
        let out = m.run(&row_claims(desc, cols, r), &bits_point(r, n), ch, None);
        if let Some(i) = out.constraints.iter().position(|c| *c != F::ZERO) {
            return Err((r, i));
        }
        for s in out.sums {
            sums = sums.add(s);
        }
    }
    if sums != F::ZERO {
        return Err((usize::MAX, usize::MAX));
    }
    Ok(())
}

/// The verifier `Config` of a registered description (`interface::config_params`), bound to
/// the SHA-256 of the description.
pub fn config_from_air<'a>(air: &Air<'a>, air_hash: [u8; 32]) -> Config<'a> {
    use aspis_stark::config::{MAX_DIGITS, MAX_POINTS};
    use aspis_stark_air::interface::{config_params, RowOffset as AR};
    let p = config_params(air);
    let mut points = [aspis_stark::RowOffset::Current; MAX_POINTS];
    for i in 0..p.num_points.min(MAX_POINTS) {
        points[i] = match p.points[i] {
            AR::Current => aspis_stark::RowOffset::Current,
            AR::Next => aspis_stark::RowOffset::Next,
            AR::Xor(m) => aspis_stark::RowOffset::Xor(m),
        };
    }
    let mut tau = [0u8; MAX_DIGITS];
    tau.copy_from_slice(&p.tau[..MAX_DIGITS]);
    Config {
        log_rows: p.log_rows,
        base_cols: p.base_cols,
        c2_ext_cols: p.c2_ext_cols,
        c1_ext_cols: p.c1_ext_cols,
        points,
        num_points: p.num_points,
        tau,
        pre_c2_challenges: p.pre_c2_challenges,
        post_c2_challenges: p.post_c2_challenges,
        zk: p.zk_mask_col.map(|mask_col| aspis_stark::ZkLayout { mask_col }),
        sumcheck_degree: p.sumcheck_degree,
        log_blowup: p.log_blowup,
        queries: p.queries,
        query_blocks: p.query_blocks,
        query_draws: p.query_draws,
        ood_points: p.ood_points,
        ood_max_attempts: p.ood_max_attempts,
        slot_nodes: p.slot_nodes,
        fold_log_arity: p.fold_log_arity,
        magic: p.magic,
        variant: p.variant,
        seed_domain: p.seed_domain,
        opening_domain: p.opening_domain,
        air_binding: aspis_stark::AirBinding::Hash(air_hash),
    }
}

/// Errors of [`prove_air`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirProveError {
    /// The description fails `aspis_stark_air::validate` or `builder::decode`.
    Description(aspis_stark_air::Error),
    Prove(crate::ProveError),
}

/// Prover randomness of [`prove_air`].
pub enum AirRandomness<'a> {
    /// Everything from one 32-byte secret seed ([`crate::mask::from_seed`]): leaf salts and,
    /// if the description has a mask column, that column's values; the sumcheck mask is zero
    /// and the verifier uses the core's `NoZk` weights. `c1_ext` excludes the mask column.
    Seed([u8; 32]),
    /// The circuit's own zero-knowledge tables and salts (configuration 1 as an AIR);
    /// `c1_ext` includes the mask column if there is one.
    Explicit { zk: Option<&'a (dyn crate::ProverZk + Sync)>, salts: crate::SaltSeeds },
}

/// Proves a trace against an AIR description (checked by `aspis_stark_air::validate`).
/// `base` and `c1_ext` are the base and C1 extension columns in row order; the C2 columns
/// are built by [`build_helpers`], the mask column as `rnd` says.
pub fn prove_air<H: aspis_stark::Digest32 + Sync>(
    desc_bytes: &[u8],
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    unchecked: bool,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    aspis_stark_air::validate(desc_bytes).map_err(AirProveError::Description)?;
    let air = aspis_stark_air::view(desc_bytes).map_err(AirProveError::Description)?;
    let desc = aspis_stark_air::builder::decode(desc_bytes).map_err(AirProveError::Description)?;
    let air_hash = hash.digest(&[desc_bytes]);
    let cfg = config_from_air(&air, air_hash);
    prove_air_config(air, &desc, &cfg, public, base, c1_ext, rnd, unchecked, false, hash)
}

/// [`prove_air`] with an explicit verifier configuration (the one `config_from_air` gives,
/// possibly with changed commitment parameters). With `beyond_limits` the configuration is
/// not validated (measurements at sizes the core does not admit).
#[allow(clippy::too_many_arguments)]
pub fn prove_air_config<H: aspis_stark::Digest32 + Sync>(
    air: Air<'_>,
    desc: &Desc,
    cfg: &Config,
    public: &[&[u8]],
    base: &[Vec<u32>],
    c1_ext: &[Vec<F>],
    rnd: &AirRandomness<'_>,
    unchecked: bool,
    beyond_limits: bool,
    hash: H,
) -> Result<(Vec<u8>, crate::prove::Timings), AirProveError> {
    let eval = AirEvaluator { air };
    let pubs = concat(public);
    let base_f: Vec<Vec<F>> = base.iter().map(|c| c.iter().map(|&v| lift(v)).collect()).collect();
    let n_c2 = cfg.c2_ext_cols;
    let nch = cfg.num_challenges();
    let nb = cfg.base_cols;
    let zero = crate::mask::ZeroMask(cfg.log_rows as usize);
    // Mask column placement (seed mode): a C1 column is inserted into `c1_ext`, a C2 column
    // is written by the helper builder.
    let (zk, salts, c1_full, c2_mask): (Option<&(dyn crate::ProverZk + Sync)>, _, std::borrow::Cow<[Vec<F>]>, Option<(usize, Vec<F>)>) = match rnd {
        AirRandomness::Explicit { zk, salts } => (*zk, *salts, std::borrow::Cow::Borrowed(c1_ext), None),
        AirRandomness::Seed(seed) => {
            let (salts, col) = crate::mask::from_seed(hash, seed, cfg.log_rows);
            match cfg.zk {
                None => (None, salts, std::borrow::Cow::Borrowed(c1_ext), None),
                Some(z) if z.mask_col >= nb + n_c2 => {
                    let at = z.mask_col - nb - n_c2;
                    if at > c1_ext.len() {
                        return Err(AirProveError::Prove(crate::ProveError::Shape));
                    }
                    let mut v = c1_ext.to_vec();
                    v.insert(at, col);
                    (Some(&zero), salts, std::borrow::Cow::Owned(v), None)
                }
                Some(z) => (Some(&zero), salts, std::borrow::Cow::Borrowed(c1_ext), Some((z.mask_col - nb, col))),
            }
        }
    };
    let c1_ref: &[Vec<F>] = &c1_full;
    let builder = |pre: &[F]| -> Result<Vec<Vec<F>>, crate::ProveError> {
        let mut ch = pre.to_vec();
        ch.resize(nch, F::ZERO);
        let mut c2 = build_helpers(desc, air, &pubs, &base_f, c1_ref, n_c2, &ch);
        if let Some((i, col)) = &c2_mask {
            c2[*i] = col.clone();
        }
        Ok(c2)
    };
    let inp = crate::ProveInput { cfg, public, eval: &eval, base, c1_ext: c1_ref, c2: &builder, zk, salts, unchecked };
    if beyond_limits {
        crate::prove::prove_timed_beyond_limits(&inp, hash).map_err(AirProveError::Prove)
    } else {
        crate::prove::prove_timed(&inp, hash).map_err(AirProveError::Prove)
    }
}
