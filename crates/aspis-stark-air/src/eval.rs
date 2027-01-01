//! The constraint interpreter.
//!
//! `evaluate` runs the program of a description that passed `validate`.
//! Validation guarantees that every operand is in range, so the only checks
//! made here are on the run-time inputs (section 2 of `AIR-FORMAT.md`).

use crate::air::{pub_offset, public_buffer_len, table_view, Air, Error};
use crate::field::*;
use crate::format::*;
use crate::logup::logup;
use crate::poseidon::{pos2, Pos2In, PoseidonParams};
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

/// Constraint values and sum terms produced by one run of the program.
pub struct Outputs {
    pub constraints: Vec<F>,
    pub sums: Vec<F>,
}

/// Check the public-input buffer against the declared types.
pub fn check_publics(air: &Air, publics: &[u8]) -> Result<(), Error> {
    if publics.len() != public_buffer_len(air) {
        return Err(Error::Input);
    }
    let mut p = 0u32;
    while p < air.n_small {
        let v = rd_u32(publics, 4 * p as usize);
        if v >= P_U32 {
            return Err(Error::Input);
        }
        if air.bytes[air.pub_types + p as usize] == PUB_BIT && v > 1 {
            return Err(Error::Input);
        }
        p += 1;
    }
    let mut at = 4 * air.n_small as usize;
    while at < publics.len() {
        if rd_u32(publics, at) >= P_U32 {
            return Err(Error::Input);
        }
        at += 4;
    }
    Ok(())
}

#[inline(always)]
fn load_pub(air: &Air, publics: &[u8], p: u32) -> F {
    let at = pub_offset(air, p);
    if p < air.n_small {
        lift(rd_u32(publics, at))
    } else {
        Quintic([
            rd_u32(publics, at),
            rd_u32(publics, at + 4),
            rd_u32(publics, at + 8),
            rd_u32(publics, at + 12),
            rd_u32(publics, at + 16),
        ])
    }
}

#[inline(always)]
fn scalar(publics: &[u8], sr: u32) -> u32 {
    if sr < PUB_REF {
        sr
    } else {
        rd_u32(publics, 4 * (sr - PUB_REF) as usize)
    }
}

/// `LANES` (version 2): `d = sum_{t open} sr_t r_t`. The validator bounds
/// the sum of the largest possible products by `2^64 - 1`, so the five
/// accumulators are reduced once, at the end.
#[inline(never)]
fn lanes(publics: &[u8], regs: &mut [F], ins: &[u8]) {
    let d = rd_u16(ins, 1) as usize;
    let m = rd_u8(ins, 3) as usize;
    let terms = &ins[4..4 + LANES_TERM_BYTES * m];
    let (mut a0, mut a1, mut a2, mut a3, mut a4) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for c in terms.chunks_exact(LANES_TERM_BYTES) {
        let gate = c[6];
        if gate != 0 {
            let bit = rd_u32(publics, 4 * u16::from_le_bytes([c[7], c[8]]) as usize) == 1;
            if bit != (gate == 1) {
                continue;
            }
        }
        let sr = u32::from_le_bytes([c[2], c[3], c[4], c[5]]);
        let s = scalar(publics, sr) as u64;
        let x = regs[u16::from_le_bytes([c[0], c[1]]) as usize].0;
        a0 += x[0] as u64 * s;
        a1 += x[1] as u64 * s;
        a2 += x[2] as u64 * s;
        a3 += x[3] as u64 * s;
        a4 += x[4] as u64 * s;
    }
    regs[d] = reduce5(&[a0, a1, a2, a3, a4]);
}

#[inline(always)]
fn pub_bit(publics: &[u8], p: u16) -> bool {
    rd_u32(publics, 4 * p as usize) == 1
}

/// `SELPROD`: tensor expansion of `alpha[first..first+len]`, most significant first.
#[inline(never)]
fn selprod(regs: &mut [F], d: usize, alpha: &[F], first: usize, len: usize) {
    regs[d] = F::ONE;
    let mut size = 1usize;
    let mut bit = 0usize;
    while bit < len {
        let x = Prepared::new(alpha[first + bit]);
        let mut idx = size;
        while idx > 0 {
            idx -= 1;
            let parent = regs[d + idx];
            let right = x.mul(parent);
            regs[d + 2 * idx] = parent.sub(right);
            regs[d + 2 * idx + 1] = right;
        }
        size <<= 1u32;
        bit += 1;
    }
}

#[inline(never)]
fn rowsel(alpha: &[F], n: usize, row: u32) -> F {
    let mut acc = F::ONE;
    let mut j = 0usize;
    while j < n {
        let bit = (row >> ((n - 1 - j) as u32)) & 1;
        let f = if bit == 1 { alpha[j] } else { F::ONE.sub(alpha[j]) };
        acc = acc.mul(f);
        j += 1;
    }
    acc
}

#[inline(never)]
fn selsum(air: &Air, regs: &[F], set: usize, hi: usize, lo: usize) -> F {
    let b = air.bytes;
    let at = air.set_at[set];
    let n_groups = rd_u8(b, at + 1) as usize;
    let mut p = at + 2;
    let mut dot = DenseDot::new();
    let mut g = 0usize;
    while g < n_groups {
        let n_lo = rd_u8(b, p) as usize;
        p += 1;
        let mut ls = [0u64; 5];
        let mut i = 0usize;
        while i < n_lo {
            acc_add(&mut ls, regs[lo + rd_u8(b, p + i) as usize]);
            i += 1;
        }
        p += n_lo;
        let n_hi = rd_u16(b, p) as usize;
        p += 2;
        let mut hs = [0u64; 5];
        let mut i = 0usize;
        while i < n_hi {
            acc_add(&mut hs, regs[hi + rd_u16(b, p + 2 * i) as usize]);
            i += 1;
        }
        p += 2 * n_hi;
        dot.push(reduce5(&hs), reduce5(&ls));
        g += 1;
    }
    dot.finish()
}

#[inline(never)]
fn dots(air: &Air, publics: &[u8], regs: &mut [F], ins: &[u8]) {
    let d = rd_u16(ins, 1) as usize;
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as usize;
    let flags = rd_u8(ins, 5);
    let mut acc = [[0u64; 5]; 17];
    let mut count = 0usize;
    let mut t = 0usize;
    while t < m {
        let at = 6 + DOTS_TERM_BYTES * t;
        let src = rd_u16(ins, at) as usize;
        let br = rd_u32(ins, at + 2);
        let gate = rd_u8(ins, at + 6);
        let open = if gate == 0 {
            true
        } else {
            let bit = pub_bit(publics, rd_u16(ins, at + 7));
            if gate == 1 {
                bit
            } else {
                !bit
            }
        };
        if open {
            let x = regs[src].0;
            // The scalar block: constant pool entries or public inputs.
            let blk: &[u8] = if br < PUB_REF {
                &air.bytes[air.const_at + 4 * br as usize..]
            } else {
                &publics[4 * (br - PUB_REF) as usize..]
            };
            let mut i = 0usize;
            while i < k {
                let s = rd_u32(blk, 4 * i) as u64;
                let a = &mut acc[i];
                a[0] += x[0] as u64 * s;
                a[1] += x[1] as u64 * s;
                a[2] += x[2] as u64 * s;
                a[3] += x[3] as u64 * s;
                a[4] += x[4] as u64 * s;
                i += 1;
            }
            acc_add(&mut acc[16], regs[src]);
            count += 1;
            // Four products of canonical values plus a reduced sum stay below 2^64.
            if count & 3 == 0 {
                let mut i = 0usize;
                while i < k {
                    let a = &mut acc[i];
                    a[0] = fold_m31(a[0]);
                    a[1] = fold_m31(a[1]);
                    a[2] = fold_m31(a[2]);
                    a[3] = fold_m31(a[3]);
                    a[4] = fold_m31(a[4]);
                    i += 1;
                }
            }
        }
        t += 1;
    }
    let mut i = 0usize;
    while i < k {
        regs[d + i] = reduce5(&acc[i]);
        i += 1;
    }
    if flags == 1 {
        regs[d + k] = reduce5(&acc[16]);
    }
}

#[inline(never)]
fn do_pos2(air: &Air, regs: &mut [F], ins: &[u8]) {
    let d = rd_u16(ins, 1) as usize;
    let z = rd_u16(ins, 3) as usize;
    let s = rd_u16(ins, 5) as usize;
    let x = rd_u16(ins, 7) as usize;
    let u = rd_u16(ins, 9) as usize;
    let blk = rd_u16(ins, 11) as usize;
    let loc = rd_u16(ins, 13) as usize;
    let rate = rd_u8(ins, 15) as usize;
    let mut inp = Box::new(Pos2In {
        z: [F::ZERO; 24],
        s: [F::ZERO; 24],
        x: [F::ZERO; 24],
        u: [F::ZERO; 3],
        blk: regs[blk],
        loc: [F::ZERO; 16],
    });
    inp.z.copy_from_slice(&regs[z..z + 24]);
    inp.s.copy_from_slice(&regs[s..s + 24]);
    inp.x.copy_from_slice(&regs[x..x + 24]);
    inp.u.copy_from_slice(&regs[u..u + 3]);
    inp.loc.copy_from_slice(&regs[loc..loc + 16]);
    let pp = PoseidonParams { b: air.bytes, at: air.poseidon_at };
    let out = pos2(&inp, rate, &pp);
    regs[d..d + 7].copy_from_slice(&out);
}

#[inline(never)]
fn do_logup(air: &Air, publics: &[u8], regs: &mut [F], ins: &[u8]) {
    let d = rd_u16(ins, 1) as usize;
    let tbl = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as usize;
    let z = rd_u16(ins, 5) as usize;
    let hi = rd_u16(ins, 7) as usize;
    let lo = rd_u16(ins, 9) as usize;
    let act = regs[rd_u16(ins, 11) as usize];
    // Registers are in range by validation, so the table view cannot fail.
    let t = match table_view(air.bytes, air.table_at[tbl]) {
        Ok(t) => t,
        Err(_) => return,
    };
    let mut lch = [[F::ZERO; 3]; 4];
    let mut j = 0usize;
    while j < k {
        let at = 13 + 6 * j;
        lch[j] = [
            regs[rd_u16(ins, at) as usize],
            regs[rd_u16(ins, at + 2) as usize],
            regs[rd_u16(ins, at + 4) as usize],
        ];
        j += 1;
    }
    let mut out = [F::ZERO; 4];
    let nh = 1usize << (air.log_rows - t.nl);
    let nlo = 1usize << t.nl;
    logup(
        air.bytes,
        &t,
        &regs[z..z + t.n_lanes as usize],
        &regs[hi..hi + nh],
        &regs[lo..lo + nlo],
        act,
        &lch[..k],
        publics,
        &mut out[..k],
    );
    regs[d..d + k].copy_from_slice(&out[..k]);
}

/// Run the program and collect the emitted constraint values and sum terms.
///
/// `claims` holds `n_open * n_cols` values, opening-major; `alpha` holds
/// `log_rows` values; `ch` holds `n_ch` values.
pub fn run(air: &Air, publics: &[u8], claims: &[F], alpha: &[F], ch: &[F]) -> Result<Outputs, Error> {
    check_publics(air, publics)?;
    let n_cols = air.n_cols as usize;
    if claims.len() != air.n_open as usize * n_cols
        || alpha.len() != air.log_rows as usize
        || ch.len() != air.n_ch as usize
    {
        return Err(Error::Input);
    }
    let code = &air.bytes[air.code_at..air.code_end];
    let mut regs: Vec<F> = vec![F::ZERO; air.n_regs as usize];
    regs[1] = F::ONE;
    let mut out = Outputs { constraints: Vec::new(), sums: Vec::new() };
    let mut pc = 0usize;
    let mut left = air.n_instr;
    while left > 0 {
        let ins = &code[pc..];
        let op = ins[0];
        match op {
            OP_ADD | OP_SUB | OP_MUL => {
                let d = rd_u16(ins, 1) as usize;
                let a = regs[rd_u16(ins, 3) as usize];
                let b = regs[rd_u16(ins, 5) as usize];
                regs[d] = if op == OP_ADD {
                    a.add(b)
                } else if op == OP_SUB {
                    a.sub(b)
                } else {
                    a.mul(b)
                };
                pc += 7;
            }
            OP_SQR => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = regs[rd_u16(ins, 3) as usize].square();
                pc += 5;
            }
            OP_SQSUB => {
                let d = rd_u16(ins, 1) as usize;
                let a = regs[rd_u16(ins, 3) as usize];
                regs[d] = a.square().sub(a);
                pc += 5;
            }
            OP_MULC => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = mul_scalar(regs[rd_u16(ins, 3) as usize], rd_u32(ins, 5));
                pc += 9;
            }
            OP_ADDC => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = add_scalar(regs[rd_u16(ins, 3) as usize], rd_u32(ins, 5));
                pc += 9;
            }
            OP_FMA => {
                let d = rd_u16(ins, 1) as usize;
                let a = regs[rd_u16(ins, 3) as usize];
                let b = regs[rd_u16(ins, 5) as usize];
                let c = regs[rd_u16(ins, 7) as usize];
                regs[d] = a.mul_add(b, c);
                pc += 9;
            }
            OP_PACK4 => {
                let d = rd_u16(ins, 1) as usize;
                let v = [
                    regs[rd_u16(ins, 3) as usize],
                    regs[rd_u16(ins, 5) as usize],
                    regs[rd_u16(ins, 7) as usize],
                    regs[rd_u16(ins, 9) as usize],
                ];
                regs[d] = pack_base4(&v);
                pc += 11;
            }
            OP_PMA => {
                let d = rd_u16(ins, 1) as usize;
                let acc = regs[rd_u16(ins, 3) as usize];
                let s = regs[rd_u16(ins, 5) as usize];
                let v = [
                    regs[rd_u16(ins, 7) as usize],
                    regs[rd_u16(ins, 9) as usize],
                    regs[rd_u16(ins, 11) as usize],
                    regs[rd_u16(ins, 13) as usize],
                ];
                regs[d] = s.mul_add(pack_base4(&v), acc);
                pc += 15;
            }
            OP_SUM => {
                let d = rd_u16(ins, 1) as usize;
                let m = rd_u8(ins, 3) as usize;
                let mut acc = [0u64; 5];
                let mut t = 0usize;
                while t < m {
                    acc_add(&mut acc, regs[rd_u16(ins, 4 + 2 * t) as usize]);
                    t += 1;
                }
                regs[d] = reduce5(&acc);
                pc += 4 + 2 * m;
            }
            OP_LINC => {
                let d = rd_u16(ins, 1) as usize;
                let m = rd_u8(ins, 3) as usize;
                let mut acc = [0u64; 5];
                let mut t = 0usize;
                while t < m {
                    let at = 4 + LINC_TERM_BYTES * t;
                    let x = regs[rd_u16(ins, at) as usize].0;
                    let s = scalar(publics, rd_u32(ins, at + 2)) as u64;
                    acc[0] += x[0] as u64 * s;
                    acc[1] += x[1] as u64 * s;
                    acc[2] += x[2] as u64 * s;
                    acc[3] += x[3] as u64 * s;
                    acc[4] += x[4] as u64 * s;
                    t += 1;
                    if t & 3 == 0 {
                        acc[0] = fold_m31(acc[0]);
                        acc[1] = fold_m31(acc[1]);
                        acc[2] = fold_m31(acc[2]);
                        acc[3] = fold_m31(acc[3]);
                        acc[4] = fold_m31(acc[4]);
                    }
                }
                regs[d] = reduce5(&acc);
                pc += 4 + LINC_TERM_BYTES * m;
            }
            OP_LDCOL => {
                let d = rd_u16(ins, 1) as usize;
                let col = rd_u16(ins, 3) as usize;
                let o = rd_u8(ins, 5) as usize;
                regs[d] = claims[o * n_cols + col];
                pc += 6;
            }
            OP_LDCOLS => {
                let d = rd_u16(ins, 1) as usize;
                let col = rd_u16(ins, 3) as usize;
                let m = rd_u16(ins, 5) as usize;
                let o = rd_u8(ins, 7) as usize;
                let src = o * n_cols + col;
                regs[d..d + m].copy_from_slice(&claims[src..src + m]);
                pc += 8;
            }
            OP_LDPUB => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = load_pub(air, publics, rd_u16(ins, 3) as u32);
                pc += 5;
            }
            OP_LDCH => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = ch[rd_u16(ins, 3) as usize];
                pc += 5;
            }
            OP_LDCHS => {
                let d = rd_u16(ins, 1) as usize;
                let i = rd_u16(ins, 3) as usize;
                let m = rd_u16(ins, 5) as usize;
                regs[d..d + m].copy_from_slice(&ch[i..i + m]);
                pc += 7;
            }
            OP_LDK => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = lift(rd_u32(ins, 3));
                pc += 7;
            }
            OP_MULP => {
                let d = rd_u16(ins, 1) as usize;
                let a = regs[rd_u16(ins, 3) as usize];
                let p = rd_u16(ins, 5) as usize;
                regs[d] = mul_scalar(a, rd_u32(publics, 4 * p));
                pc += 7;
            }
            OP_SEL => {
                let d = rd_u16(ins, 1) as usize;
                let p = rd_u16(ins, 3);
                let a = rd_u16(ins, 5) as usize;
                let b = rd_u16(ins, 7) as usize;
                regs[d] = if pub_bit(publics, p) { regs[a] } else { regs[b] };
                pc += 9;
            }
            OP_EMIT => {
                out.constraints.push(regs[rd_u16(ins, 1) as usize]);
                pc += 3;
            }
            OP_EMITSUM => {
                out.sums.push(regs[rd_u16(ins, 1) as usize]);
                pc += 3;
            }
            OP_SELPROD => {
                let d = rd_u16(ins, 1) as usize;
                let first = rd_u8(ins, 3) as usize;
                let len = rd_u8(ins, 4) as usize;
                selprod(&mut regs, d, alpha, first, len);
                pc += 5;
            }
            OP_ROWSEL => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = rowsel(alpha, air.log_rows as usize, rd_u32(ins, 3));
                pc += 7;
            }
            OP_SELSUM => {
                let d = rd_u16(ins, 1) as usize;
                let set = rd_u8(ins, 3) as usize;
                let hi = rd_u16(ins, 4) as usize;
                let lo = rd_u16(ins, 6) as usize;
                regs[d] = selsum(air, &regs, set, hi, lo);
                pc += 8;
            }
            OP_LANES => {
                let m = rd_u8(ins, 3) as usize;
                lanes(publics, &mut regs, ins);
                pc += 4 + LANES_TERM_BYTES * m;
            }
            OP_DOTS => {
                let m = rd_u8(ins, 3) as usize;
                dots(air, publics, &mut regs, ins);
                pc += 6 + DOTS_TERM_BYTES * m;
            }
            OP_POS2 => {
                do_pos2(air, &mut regs, ins);
                pc += 16;
            }
            OP_LOGUP => {
                let k = rd_u8(ins, 4) as usize;
                do_logup(air, publics, &mut regs, ins);
                pc += 13 + 6 * k;
            }
            _ => return Err(Error::Opcode),
        }
        left -= 1;
    }
    Ok(out)
}

/// `eq(zeta, alpha) * sum_i theta^i C_i + sum_j S_j` (section 2 of `AIR-FORMAT.md`).
pub fn combine(air: &Air, outputs: &Outputs, alpha: &[F], ch: &[F]) -> F {
    let c = &outputs.constraints;
    let theta = Prepared::new(ch[air.theta as usize]);
    let mut comp = F::ZERO;
    let mut i = c.len();
    while i > 0 {
        i -= 1;
        comp = theta.mul_add(comp, c[i]);
    }
    let n = air.log_rows as usize;
    let zc = air.zc as usize;
    let eq = eq_poly(&ch[zc..zc + n], alpha, n);
    let mut acc = eq.mul(comp);
    let mut j = 0usize;
    while j < outputs.sums.len() {
        acc = acc.add(outputs.sums[j]);
        j += 1;
    }
    if air.masked { acc.mul(F::ONE.sub(alpha[0])) } else { acc }
}

/// Evaluate a registered description on one set of inputs.
pub fn evaluate(air: &Air, publics: &[u8], claims: &[F], alpha: &[F], ch: &[F]) -> Result<F, Error> {
    let outputs = run(air, publics, claims, alpha, ch)?;
    Ok(combine(air, &outputs, alpha, ch))
}
