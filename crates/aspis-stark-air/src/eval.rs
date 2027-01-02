//! The constraint interpreter.
//!
//! `evaluate` runs the program of a description that passed `validate`.
//! Validation guarantees that every operand is in range, so the only checks
//! made here are on the run-time inputs (section 2 of `AIR-FORMAT.md`).

use crate::air::{public_buffer_len, table_view, Air, Error};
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

#[inline(always)]
fn check_publics_inner(
    bytes: &[u8],
    pub_types: usize,
    n_small: u32,
    expected: usize,
    publics: &[u8],
) -> Result<(), Error> {
    if publics.len() != expected {
        return Err(Error::Input);
    }
    let mut ok = true;
    let mut p = 0u32;
    while p < n_small && ok {
        let v = rd_u32(publics, 4 * p as usize);
        if v >= P_U32 || (bytes[pub_types + p as usize] == PUB_BIT && v > 1) {
            ok = false;
        }
        p += 1;
    }
    let mut at = 4 * n_small as usize;
    while at < publics.len() && ok {
        if rd_u32(publics, at) >= P_U32 {
            ok = false;
        }
        at += 4;
    }
    if ok {
        Ok(())
    } else {
        Err(Error::Input)
    }
}

/// Check the public-input buffer against the declared types.
pub fn check_publics(air: &Air, publics: &[u8]) -> Result<(), Error> {
    check_publics_inner(air.bytes, air.pub_types, air.n_small, public_buffer_len(air), publics)
}

#[inline(always)]
fn load_pub_inner(n_small: u32, publics: &[u8], p: u32) -> F {
    let at = if p < n_small {
        4 * p as usize
    } else {
        4 * n_small as usize + 20 * (p - n_small) as usize
    };
    if p < n_small {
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
    let mut terms = &ins[4..4 + LANES_TERM_BYTES * m];
    let (mut a0, mut a1, mut a2, mut a3, mut a4) = (0u64, 0u64, 0u64, 0u64, 0u64);
    while terms.len() >= LANES_TERM_BYTES {
        let (c, next) = terms.split_at(LANES_TERM_BYTES);
        terms = next;
        let gate = c[6];
        let open = if gate == 0 {
            true
        } else {
            let bit = rd_u32(publics, 4 * u16::from_le_bytes([c[7], c[8]]) as usize) == 1;
            bit == (gate == 1)
        };
        if open {
            let sr = u32::from_le_bytes([c[2], c[3], c[4], c[5]]);
            let s = scalar(publics, sr) as u64;
            let x = regs[u16::from_le_bytes([c[0], c[1]]) as usize].0;
            a0 += x[0] as u64 * s;
            a1 += x[1] as u64 * s;
            a2 += x[2] as u64 * s;
            a3 += x[3] as u64 * s;
            a4 += x[4] as u64 * s;
        }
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
fn selsum(b: &[u8], at: usize, regs: &[F], hi: usize, lo: usize) -> F {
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

#[inline(always)]
fn dots_accum_k(mut blk: &[u8], x: [u32; 5], acc: &mut [[u64; 5]]) {
    let k = acc.len();
    let (x0, x1, x2, x3, x4) = (x[0] as u64, x[1] as u64, x[2] as u64, x[3] as u64, x[4] as u64);
    let mut i = 0usize;
    while blk.len() >= 4 && i < k {
        let (w, next) = blk.split_at(4);
        blk = next;
        let s = u32::from_le_bytes([w[0], w[1], w[2], w[3]]) as u64;
        let a = &mut acc[i];
        a[0] += x0 * s;
        a[1] += x1 * s;
        a[2] += x2 * s;
        a[3] += x3 * s;
        a[4] += x4 * s;
        i += 1;
    }
}

#[inline(always)]
fn dots_fold_k(acc: &mut [[u64; 5]]) {
    let mut i = 0usize;
    while i < acc.len() {
        let a = &mut acc[i];
        a[0] = fold_m31(a[0]);
        a[1] = fold_m31(a[1]);
        a[2] = fold_m31(a[2]);
        a[3] = fold_m31(a[3]);
        a[4] = fold_m31(a[4]);
        i += 1;
    }
}

#[inline(never)]
fn dots(bytes: &[u8], const_at: usize, publics: &[u8], regs: &mut [F], ins: &[u8]) {
    let d = rd_u16(ins, 1) as usize;
    let m = rd_u8(ins, 3) as usize;
    let k = rd_u8(ins, 4) as usize;
    let flags = rd_u8(ins, 5);
    let mut acc = [[0u64; 5]; 17];
    let mut count = 0usize;
    let mut terms = &ins[6..6 + DOTS_TERM_BYTES * m];
    while terms.len() >= DOTS_TERM_BYTES {
        let (term, next) = terms.split_at(DOTS_TERM_BYTES);
        terms = next;
        let gate = term[6];
        let open = if gate == 0 {
            true
        } else {
            let bit = pub_bit(publics, u16::from_le_bytes([term[7], term[8]]));
            if gate == 1 { bit } else { !bit }
        };
        if open {
            let src = u16::from_le_bytes([term[0], term[1]]) as usize;
            let br = u32::from_le_bytes([term[2], term[3], term[4], term[5]]);
            let r = regs[src];
            let blk: &[u8] = if br < PUB_REF {
                let off = const_at + 4 * br as usize;
                &bytes[off..off + 4 * k]
            } else {
                let off = 4 * (br - PUB_REF) as usize;
                &publics[off..off + 4 * k]
            };
            dots_accum_k(blk, r.0, &mut acc[..k]);
            acc_add(&mut acc[16], r);
            count += 1;
            // Four products of canonical values plus a reduced sum stay below 2^64.
            if count & 3 == 0 {
                dots_fold_k(&mut acc[..k]);
            }
        }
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
fn do_pos2(bytes: &[u8], poseidon_at: usize, regs: &mut [F], ins: &[u8]) {
    if ins.len() < 16 {
        return;
    }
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
    let pp = PoseidonParams { b: bytes, at: poseidon_at };
    let out = pos2(&inp, rate, &pp);
    regs[d..d + 7].copy_from_slice(&out);
}

#[inline(never)]
fn do_logup(bytes: &[u8], table_off: usize, log_rows: u32, publics: &[u8], regs: &mut [F], ins: &[u8]) {
    if ins.len() < 13 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let k = rd_u8(ins, 4) as usize;
    let z = rd_u16(ins, 5) as usize;
    let hi = rd_u16(ins, 7) as usize;
    let lo = rd_u16(ins, 9) as usize;
    let act = regs[rd_u16(ins, 11) as usize];
    // Registers are in range by validation, so the table view cannot fail.
    let t = match table_view(bytes, table_off) {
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
    let nh = 1usize << (log_rows - t.nl);
    let nlo = 1usize << t.nl;
    logup(
        bytes,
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

#[inline(never)]
fn op_mul(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 7 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let a = regs[rd_u16(ins, 3) as usize];
    let b = regs[rd_u16(ins, 5) as usize];
    regs[d] = a.mul(b);
}

#[inline(never)]
fn op_sqr(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 5 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    regs[d] = regs[rd_u16(ins, 3) as usize].square();
}

#[inline(never)]
fn op_sqsub(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 5 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let a = regs[rd_u16(ins, 3) as usize];
    regs[d] = a.square().sub(a);
}

#[inline(never)]
fn op_mulc(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 9 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    regs[d] = mul_scalar(regs[rd_u16(ins, 3) as usize], rd_u32(ins, 5));
}

#[inline(never)]
fn op_addc(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 9 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    regs[d] = add_scalar(regs[rd_u16(ins, 3) as usize], rd_u32(ins, 5));
}

#[inline(never)]
fn op_mulp(publics: &[u8], regs: &mut [F], ins: &[u8]) {
    if ins.len() < 7 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let a = regs[rd_u16(ins, 3) as usize];
    let p = rd_u16(ins, 5) as usize;
    regs[d] = mul_scalar(a, rd_u32(publics, 4 * p));
}

#[inline(never)]
fn op_fma(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 9 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let a = regs[rd_u16(ins, 3) as usize];
    let b = regs[rd_u16(ins, 5) as usize];
    let c = regs[rd_u16(ins, 7) as usize];
    regs[d] = a.mul_add(b, c);
}

#[inline(always)]
fn pack_base4_4(x0: [u32; 5], x1: [u32; 5], x2: [u32; 5], x3: [u32; 5]) -> F {
    let t0 = (x1[4] as u64) + (x2[3] as u64) + (x3[2] as u64);
    let t1 = (x2[4] as u64) + (x3[3] as u64);
    Quintic([
        red1((x0[0] as u64) + 6 * t0),
        red1((x0[1] as u64) + (x1[0] as u64) + t0 + 6 * t1),
        red1((x0[2] as u64) + (x1[1] as u64) + (x2[0] as u64) + t1 + 6 * (x3[4] as u64)),
        red1((x0[3] as u64) + (x1[2] as u64) + (x2[1] as u64) + (x3[0] as u64) + (x3[4] as u64)),
        red1((x0[4] as u64) + (x1[3] as u64) + (x2[2] as u64) + (x3[1] as u64)),
    ])
}

#[inline(never)]
fn op_pack4(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 11 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let x0 = regs[rd_u16(ins, 3) as usize].0;
    let x1 = regs[rd_u16(ins, 5) as usize].0;
    let x2 = regs[rd_u16(ins, 7) as usize].0;
    let x3 = regs[rd_u16(ins, 9) as usize].0;
    regs[d] = pack_base4_4(x0, x1, x2, x3);
}

#[inline(never)]
fn op_pma(regs: &mut [F], ins: &[u8]) {
    if ins.len() < 15 {
        return;
    }
    let d = rd_u16(ins, 1) as usize;
    let acc = regs[rd_u16(ins, 3) as usize];
    let s = regs[rd_u16(ins, 5) as usize];
    let x0 = regs[rd_u16(ins, 7) as usize].0;
    let x1 = regs[rd_u16(ins, 9) as usize].0;
    let x2 = regs[rd_u16(ins, 11) as usize].0;
    let x3 = regs[rd_u16(ins, 13) as usize].0;
    regs[d] = s.mul_add(pack_base4_4(x0, x1, x2, x3), acc);
}

#[inline(never)]
fn op_sum(regs: &mut [F], ins: &[u8], m: usize) {
    let d = rd_u16(ins, 1) as usize;
    let mut acc = [0u64; 5];
    let mut tail = &ins[4..4 + 2 * m];
    while tail.len() >= 2 {
        let (w, next) = tail.split_at(2);
        tail = next;
        acc_add(&mut acc, regs[u16::from_le_bytes([w[0], w[1]]) as usize]);
    }
    regs[d] = reduce5(&acc);
}

#[inline(never)]
fn op_linc(publics: &[u8], regs: &mut [F], ins: &[u8], m: usize) {
    let d = rd_u16(ins, 1) as usize;
    let mut acc = [0u64; 5];
    let mut tail = &ins[4..4 + LINC_TERM_BYTES * m];
    let mut t = 0usize;
    while tail.len() >= LINC_TERM_BYTES {
        let (c, next) = tail.split_at(LINC_TERM_BYTES);
        tail = next;
        let x = regs[u16::from_le_bytes([c[0], c[1]]) as usize].0;
        let s = scalar(publics, u32::from_le_bytes([c[2], c[3], c[4], c[5]])) as u64;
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
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn run_inner(
    bytes: &[u8],
    mut code: &[u8],
    n_instr: usize,
    n_cols: usize,
    n_regs: usize,
    n_small: u32,
    const_at: usize,
    poseidon_at: usize,
    log_rows: u32,
    set_at: &[usize; 16],
    table_at: &[usize; 4],
    publics: &[u8],
    claims: &[F],
    alpha: &[F],
    ch: &[F],
) -> Result<Outputs, Error> {
    let mut regs: Vec<F> = vec![F::ZERO; n_regs];
    regs[1] = F::ONE;
    let mut out = Outputs { constraints: Vec::new(), sums: Vec::new() };
    let mut left = n_instr;
    while left > 0 {
        let ins = code;
        let op = ins[0];
        let step = match op {
            OP_ADD | OP_SUB => {
                let d = rd_u16(ins, 1) as usize;
                let a = regs[rd_u16(ins, 3) as usize];
                let b = regs[rd_u16(ins, 5) as usize];
                regs[d] = if op == OP_ADD { a.add(b) } else { a.sub(b) };
                7
            }
            OP_MUL => {
                op_mul(&mut regs, ins);
                7
            }
            OP_SQR => {
                op_sqr(&mut regs, ins);
                5
            }
            OP_SQSUB => {
                op_sqsub(&mut regs, ins);
                5
            }
            OP_MULC => {
                op_mulc(&mut regs, ins);
                9
            }
            OP_ADDC => {
                op_addc(&mut regs, ins);
                9
            }
            OP_FMA => {
                op_fma(&mut regs, ins);
                9
            }
            OP_PACK4 => {
                op_pack4(&mut regs, ins);
                11
            }
            OP_PMA => {
                op_pma(&mut regs, ins);
                15
            }
            OP_SUM => {
                let m = rd_u8(ins, 3) as usize;
                op_sum(&mut regs, ins, m);
                4 + 2 * m
            }
            OP_LINC => {
                let m = rd_u8(ins, 3) as usize;
                op_linc(publics, &mut regs, ins, m);
                4 + LINC_TERM_BYTES * m
            }
            OP_LDCOL => {
                let d = rd_u16(ins, 1) as usize;
                let col = rd_u16(ins, 3) as usize;
                let o = rd_u8(ins, 5) as usize;
                regs[d] = claims[o * n_cols + col];
                6
            }
            OP_LDCOLS => {
                let d = rd_u16(ins, 1) as usize;
                let col = rd_u16(ins, 3) as usize;
                let m = rd_u16(ins, 5) as usize;
                let o = rd_u8(ins, 7) as usize;
                let src = o * n_cols + col;
                regs[d..d + m].copy_from_slice(&claims[src..src + m]);
                8
            }
            OP_LDPUB => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = load_pub_inner(n_small, publics, rd_u16(ins, 3) as u32);
                5
            }
            OP_LDCH => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = ch[rd_u16(ins, 3) as usize];
                5
            }
            OP_LDCHS => {
                let d = rd_u16(ins, 1) as usize;
                let i = rd_u16(ins, 3) as usize;
                let m = rd_u16(ins, 5) as usize;
                regs[d..d + m].copy_from_slice(&ch[i..i + m]);
                7
            }
            OP_LDK => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = lift(rd_u32(ins, 3));
                7
            }
            OP_MULP => {
                op_mulp(publics, &mut regs, ins);
                7
            }
            OP_SEL => {
                let d = rd_u16(ins, 1) as usize;
                let p = rd_u16(ins, 3);
                let a = rd_u16(ins, 5) as usize;
                let b = rd_u16(ins, 7) as usize;
                regs[d] = if pub_bit(publics, p) { regs[a] } else { regs[b] };
                9
            }
            OP_EMIT => {
                out.constraints.push(regs[rd_u16(ins, 1) as usize]);
                3
            }
            OP_EMITSUM => {
                out.sums.push(regs[rd_u16(ins, 1) as usize]);
                3
            }
            OP_SELPROD => {
                let d = rd_u16(ins, 1) as usize;
                let first = rd_u8(ins, 3) as usize;
                let len = rd_u8(ins, 4) as usize;
                selprod(&mut regs, d, alpha, first, len);
                5
            }
            OP_ROWSEL => {
                let d = rd_u16(ins, 1) as usize;
                regs[d] = rowsel(alpha, log_rows as usize, rd_u32(ins, 3));
                7
            }
            OP_SELSUM => {
                let d = rd_u16(ins, 1) as usize;
                let set = rd_u8(ins, 3) as usize;
                let hi = rd_u16(ins, 4) as usize;
                let lo = rd_u16(ins, 6) as usize;
                regs[d] = selsum(bytes, set_at[set], &regs, hi, lo);
                8
            }
            OP_LANES => {
                let m = rd_u8(ins, 3) as usize;
                lanes(publics, &mut regs, ins);
                4 + LANES_TERM_BYTES * m
            }
            OP_DOTS => {
                let m = rd_u8(ins, 3) as usize;
                dots(bytes, const_at, publics, &mut regs, ins);
                6 + DOTS_TERM_BYTES * m
            }
            OP_POS2 => {
                do_pos2(bytes, poseidon_at, &mut regs, ins);
                16
            }
            OP_LOGUP => {
                let tbl = rd_u8(ins, 3) as usize;
                let k = rd_u8(ins, 4) as usize;
                do_logup(bytes, table_at[tbl], log_rows, publics, &mut regs, ins);
                13 + 6 * k
            }
            _ => return Err(Error::Opcode),
        };
        code = &code[step..];
        left -= 1;
    }
    Ok(out)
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
    run_inner(
        air.bytes,
        code,
        air.n_instr as usize,
        n_cols,
        air.n_regs as usize,
        air.n_small,
        air.const_at,
        air.poseidon_at,
        air.log_rows,
        &air.set_at,
        &air.table_at,
        publics,
        claims,
        alpha,
        ch,
    )
}

#[inline(always)]
fn combine_inner(theta_val: F, constraints: &[F], zc_slice: &[F], alpha: &[F], n: usize, sums: &[F]) -> F {
    let theta = Prepared::new(theta_val);
    let mut comp = F::ZERO;
    let mut i = constraints.len();
    while i > 0 {
        i -= 1;
        comp = theta.mul_add(comp, constraints[i]);
    }
    let eq = eq_poly(zc_slice, alpha, n);
    let mut acc = eq.mul(comp);
    let mut j = 0usize;
    while j < sums.len() {
        acc = acc.add(sums[j]);
        j += 1;
    }
    acc
}

/// `eq(zeta, alpha) * sum_i theta^i C_i + sum_j S_j` (section 2 of `AIR-FORMAT.md`).
pub fn combine(air: &Air, outputs: &Outputs, alpha: &[F], ch: &[F]) -> F {
    let n = air.log_rows as usize;
    let zc = air.zc as usize;
    let acc = combine_inner(ch[air.theta as usize], &outputs.constraints, &ch[zc..zc + n], alpha, n, &outputs.sums);
    if air.masked { acc.mul(air.gate(&alpha[..n])) } else { acc }
}

/// Evaluate a registered description on one set of inputs.
pub fn evaluate(air: &Air, publics: &[u8], claims: &[F], alpha: &[F], ch: &[F]) -> Result<F, Error> {
    let outputs = run(air, publics, claims, alpha, ch)?;
    Ok(combine(air, &outputs, alpha, ch))
}
