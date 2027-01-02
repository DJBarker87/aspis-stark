//! Verbatim-oracle differential tests for `air.rs` (`row_claims`, `bits_point`, `RowMachine`,
//! `helper_columns`, `try_build_helpers`, `build_helpers`, `check_rows`).

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::table_view;
    use solmath_stark_air::builder::{Desc, Instr};
    use solmath_stark_air::logup::logup;
    use solmath_stark_air::poseidon::{pos2, Pos2In, PoseidonParams};
    use solmath_stark_air::{Air, Outputs};
    use solmath_stark_prover::air::HelperValues;
    use solmath_stark_prover::poly::lift;
    use solmath_stark_prover::{ProveError, F};
    use solmath_fields::quintic::pack_base4;

    const PUB_REF: u32 = 0x8000_0000;

    fn rd_u32(b: &[u8], at: usize) -> u32 {
        u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
    }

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

    pub fn bits_point(r: usize, n: usize) -> Vec<F> {
        (0..n).map(|j| if (r >> (n - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO }).collect()
    }

    pub fn run_inner(
        desc: &Desc,
        air: Air<'_>,
        publics: &[u8],
        claims: &[F],
        point: &[F],
        ch: &[F],
        mut helpers: Option<&mut HelperValues>,
        fail_on_pole: bool,
    ) -> Result<Outputs, ProveError> {
        let mut pub_at = Vec::with_capacity(desc.pub_types.len());
        let mut at = 0usize;
        for t in &desc.pub_types {
            pub_at.push(at);
            at += if *t == 2 { 20 } else { 4 };
        }
        let pub_raw = |p: usize| rd_u32(publics, pub_at[p]);
        let pub_f = |p: usize| {
            let a = pub_at[p];
            if desc.pub_types[p] == 2 {
                F([
                    rd_u32(publics, a),
                    rd_u32(publics, a + 4),
                    rd_u32(publics, a + 8),
                    rd_u32(publics, a + 12),
                    rd_u32(publics, a + 16),
                ])
            } else {
                lift(rd_u32(publics, a))
            }
        };
        let scalar = |sr: u32| if sr < PUB_REF { sr } else { pub_raw((sr - PUB_REF) as usize) };
        let block_scalar = |br: u32, i: usize| {
            if br < PUB_REF {
                desc.consts[br as usize + i]
            } else {
                pub_raw((br - PUB_REF) as usize + i)
            }
        };
        let gate_open = |gate: u8, gp: u16| match gate {
            0 => true,
            1 => pub_raw(gp as usize) == 1,
            _ => pub_raw(gp as usize) != 1,
        };

        let n = desc.log_rows as usize;
        let ncols = (desc.n_base + desc.n_c2 + desc.n_c1) as usize;
        let mut regs = vec![F::ZERO; desc.n_regs as usize];
        regs[1] = F::ONE;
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
                Instr::Lanes { d, t } => {
                    let mut acc = F::ZERO;
                    for term in t {
                        if gate_open(term.gate, term.gate_pub) {
                            acc = acc.add(regs[term.r as usize].mul(lift(scalar(term.sr))));
                        }
                    }
                    regs[*d as usize] = acc;
                    src[*d as usize] = None;
                }
                Instr::Linc { d, t } => {
                    let mut acc = F::ZERO;
                    for (r, sr) in t {
                        acc = acc.add(regs[*r as usize].mul(lift(scalar(*sr))));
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
                    regs[*d as usize] = pub_f(*p as usize);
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
                    regs[*d as usize] = regs[*a as usize].mul(lift(pub_raw(*p as usize)));
                    src[*d as usize] = None;
                }
                Instr::Sel { d, p, a, b } => {
                    regs[*d as usize] = if pub_raw(*p as usize) == 1 { regs[*a as usize] } else { regs[*b as usize] };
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
                        if !gate_open(term.gate, term.gate_pub) {
                            continue;
                        }
                        let x = regs[term.src as usize];
                        for i in 0..k {
                            acc[i] = acc[i].add(x.mul(lift(block_scalar(term.br, i))));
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
                    let pp = PoseidonParams { b: air.bytes, at: air.poseidon_at };
                    let r = pos2(&inp, *rate as usize, &pp);
                    for i in 0..7 {
                        regs[*d as usize + i] = r[i];
                        src[*d as usize + i] = None;
                    }
                }
                Instr::LogUp { d, tbl, z, hi, lo, act, lch } => {
                    let t = table_view(air.bytes, air.table_at[*tbl as usize]).expect("validated table");
                    let nl = t.nl as usize;
                    let zv: Vec<F> = (0..t.n_lanes as usize).map(|i| regs[*z as usize + i]).collect();
                    let hv: Vec<F> = (0..1usize << (n - nl)).map(|i| regs[*hi as usize + i]).collect();
                    let lv: Vec<F> = (0..1usize << nl).map(|i| regs[*lo as usize + i]).collect();
                    let a = regs[*act as usize];
                    let k = lch.len();
                    if let Some(hvals) = helpers.as_deref_mut() {
                        let mk = |hval: F| -> Vec<[F; 3]> {
                            lch.iter().map(|(l, c, _)| [regs[*l as usize], regs[*c as usize], hval]).collect()
                        };
                        let mut o0 = vec![F::ZERO; k];
                        let mut o1 = vec![F::ZERO; k];
                        logup(air.bytes, &t, &zv, &hv, &lv, a, &mk(F::ZERO), publics, &mut o0);
                        logup(air.bytes, &t, &zv, &hv, &lv, a, &mk(F::ONE), publics, &mut o1);
                        for j in 0..k {
                            let slope = o1[j].sub(o0[j]);
                            let h = match slope.try_inv() {
                                Some(inv) => F::ZERO.sub(o0[j]).mul(inv),
                                None => {
                                    if fail_on_pole && a != F::ZERO {
                                        return Err(ProveError::Rejected);
                                    }
                                    F::ZERO
                                }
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
                    logup(air.bytes, &t, &zv, &hv, &lv, a, &l3, publics, &mut o);
                    for j in 0..k {
                        regs[*d as usize + j] = o[j];
                        src[*d as usize + j] = None;
                    }
                }
            }
        }
        Ok(out)
    }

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

    pub fn check_rows(desc: &Desc, air: Air<'_>, publics: &[u8], cols: &[Vec<F>], ch: &[F]) -> Result<(), (usize, usize)> {
        let n = desc.log_rows as usize;
        let mut sums = F::ZERO;
        for (a, b) in air.intervals() {
            for r in a as usize..b as usize {
                let out = run_inner(desc, air, publics, &row_claims(desc, cols, r), &bits_point(r, n), ch, None, false).unwrap();
                if let Some(i) = out.constraints.iter().position(|c| *c != F::ZERO) {
                    return Err((r, i));
                }
                for s in out.sums {
                    sums = sums.add(s);
                }
            }
        }
        if sums != F::ZERO {
            return Err((usize::MAX, usize::MAX));
        }
        Ok(())
    }
}

use solmath_stark_air::builder::{decode, encode};
use solmath_stark_prover::air::{
    bits_point, build_helpers, check_rows, helper_columns, row_claims, try_build_helpers,
    HelperValues, RowMachine,
};
use solmath_stark_prover::demo::{chain_air_tight, chain_trace, fib_air, fib_trace, masked_chain, pub_bytes};
use solmath_stark_prover::poly::lift;
use solmath_stark_prover::F;

#[test]
fn row_machine_and_helpers_match_oracle() {
    // 1. Fib AIR (valid + tampered)
    {
        let desc = fib_air(8, 2, 8, true);
        let bytes = encode(&desc);
        let air = solmath_stark_air::view(&bytes).unwrap();
        let (trace, pv) = fib_trace(8, 2, 3);
        let pb = pub_bytes(&pv);
        let mut cols: Vec<Vec<F>> = trace
            .iter()
            .map(|c| c.iter().map(|&v| lift(v)).collect())
            .collect();
        cols.push(vec![F::ZERO; 256]);
        let ch = vec![F::ONE; 16];

        assert_eq!(helper_columns(&desc), oracle::helper_columns(&desc));
        let m = RowMachine::new(&desc, air, &pb);
        for r in [0usize, 1, 7, 127, 255] {
            let cl_got = row_claims(&desc, &cols, r);
            let cl_want = oracle::row_claims(&desc, &cols, r);
            assert_eq!(cl_got, cl_want);
            let pt_got = bits_point(r, 8);
            let pt_want = oracle::bits_point(r, 8);
            assert_eq!(pt_got, pt_want);
            let o_got = m.run(&cl_got, &pt_got, &ch, None);
            let o_want = oracle::run_inner(&desc, air, &pb, &cl_want, &pt_want, &ch, None, false).unwrap();
            assert_eq!(o_got.constraints, o_want.constraints);
            assert_eq!(o_got.sums, o_want.sums);
        }
        assert_eq!(check_rows(&desc, air, &pb, &cols, &ch), oracle::check_rows(&desc, air, &pb, &cols, &ch));
        let mut bad = cols.clone();
        bad[1][42] = bad[1][42].add(F::ONE);
        assert_eq!(check_rows(&desc, air, &pb, &bad, &ch), oracle::check_rows(&desc, air, &pb, &bad, &ch));
        assert!(check_rows(&desc, air, &pb, &bad, &ch).is_err());
    }

    // 2. Poseidon2 chain AIR (POS2 + SelProd + SelSum + RowSel + Dots + Lanes)
    {
        let desc = chain_air_tight(8, 2, 8, true);
        let bytes = encode(&desc);
        let air = solmath_stark_air::view(&bytes).unwrap();
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (trace, pv) = chain_trace(8, init);
        let pb = pub_bytes(&pv);
        let mut cols: Vec<Vec<F>> = trace
            .iter()
            .map(|c| c.iter().map(|&v| lift(v)).collect())
            .collect();
        cols.push(vec![F::ZERO; 256]);
        let ch = vec![F([3, 5, 7, 11, 13]); 24];
        assert_eq!(helper_columns(&desc), oracle::helper_columns(&desc));
        let m = RowMachine::new(&desc, air, &pb);
        for r in [0usize, 1, 15, 16, 128, 255] {
            let cl = row_claims(&desc, &cols, r);
            let pt = bits_point(r, 8);
            let o_got = m.run(&cl, &pt, &ch, None);
            let o_want = oracle::run_inner(&desc, air, &pb, &cl, &pt, &ch, None, false).unwrap();
            assert_eq!(o_got.constraints, o_want.constraints);
            assert_eq!(o_got.sums, o_want.sums);
        }
        assert_eq!(check_rows(&desc, air, &pb, &cols, &ch), oracle::check_rows(&desc, air, &pb, &cols, &ch));
    }

    // 3. Payment v1 & v2 AIRs (LogUp + Dots + Pos2 + helper_columns)
    let vec_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    for bin in ["payment.v1", "payment.v2"] {
        let bytes = std::fs::read(vec_root.join(bin)).expect("read payment fixture");
        let desc = decode(&bytes).expect("decode payment");
        assert_eq!(helper_columns(&desc), oracle::helper_columns(&desc));
    }

    // 4. Masked chain AIR (try_build_helpers & build_helpers)
    {
        let desc = masked_chain(10, 4, 16);
        let bytes = encode(&desc);
        let air = solmath_stark_air::view(&bytes).unwrap();
        let init: [u32; 24] = core::array::from_fn(|i| 1000 + 17 * i as u32);
        let (mut trace, pv) = chain_trace(9, init);
        for col in &mut trace {
            col.resize(1024, 0);
        }
        let pb = pub_bytes(&pv);
        let base_f: Vec<Vec<F>> = trace
            .iter()
            .map(|c| c.iter().map(|&v| lift(v)).collect())
            .collect();
        let c1 = [vec![F::ZERO; 1024]];
        let ch = vec![F([2, 3, 5, 7, 11]); 24];
        let h_try = try_build_helpers(&desc, air, &pb, &base_f, &c1, desc.n_c2 as usize, &ch).expect("try_build_helpers");
        let h_un = build_helpers(&desc, air, &pb, &base_f, &c1, desc.n_c2 as usize, &ch);
        assert_eq!(h_try.len(), desc.n_c2 as usize);
        assert_eq!(h_un.len(), desc.n_c2 as usize);
        // Check RowMachine::run_checked agrees with oracle row-by-row on sampled rows
        let mut full = base_f.clone();
        full.extend(h_try.clone());
        full.extend(c1.iter().cloned());
        let m = RowMachine::new(&desc, air, &pb);
        for r in [0usize, 1, 15, 16, 511, 512, 1023] {
            let cl = row_claims(&desc, &full, r);
            let pt = bits_point(r, 10);
            let mut hv_got = HelperValues::new();
            let mut hv_want = HelperValues::new();
            let r_got = m.run_checked(&cl, &pt, &ch, Some(&mut hv_got));
            let r_want = oracle::run_inner(&desc, air, &pb, &cl, &pt, &ch, Some(&mut hv_want), true);
            assert_eq!(r_got.is_ok(), r_want.is_ok());
            assert_eq!(hv_got, hv_want);
        }
    }
}
