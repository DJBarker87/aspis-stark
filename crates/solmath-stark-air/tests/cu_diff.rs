//! Verbatim-oracle differential tests for `cu::{instruction, instruction_parts, instruction_cost}`.
#![cfg(feature = "builder")]

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::{instr_len, table_view, Air};
    use solmath_stark_air::cu::*;
    use solmath_stark_air::format::*;

    pub fn instruction(air: &Air, ins: &[u8]) -> u64 {
        let mut extra = 0u64;
        let base = instruction_parts(air, ins, &mut |_, _, e| extra += e);
        base + extra
    }

    pub fn instruction_parts(air: &Air, ins: &[u8], gated: &mut dyn FnMut(u16, u8, u64)) -> u64 {
        let b = air.bytes;
        let n = air.log_rows as u64;
        match ins[0] {
            OP_ADD => ADD,
            OP_SUB => SUB,
            OP_MUL => MUL,
            OP_SQR => SQR,
            OP_SQSUB => SQSUB,
            OP_MULC => MULC,
            OP_ADDC => ADDC,
            OP_MULP => MULP,
            OP_FMA => FMA,
            OP_PACK4 => PACK4,
            OP_PMA => PMA,
            OP_SUM => SUM_BASE + SUM_TERM * rd_u8(ins, 3) as u64,
            OP_LINC => {
                let m = rd_u8(ins, 3) as usize;
                let mut c = LINC_BASE;
                let mut t = 0usize;
                while t < m {
                    c += if rd_u32(ins, 6 + LINC_TERM_BYTES * t) >= PUB_REF {
                        LINC_TERM_PUB
                    } else {
                        LINC_TERM
                    };
                    t += 1;
                }
                c
            }
            OP_LDCOL => LDCOL,
            OP_LDPUB => {
                if (rd_u16(ins, 3) as u32) < air.n_small {
                    LDPUB
                } else {
                    LDPUB_EXT
                }
            }
            OP_LDCH => LDCH,
            OP_LDK => LDK,
            OP_LDCOLS | OP_LDCHS => LOADS_BASE + LOADS_TERM * rd_u16(ins, 5) as u64,
            OP_SEL => SEL,
            OP_EMIT => EMIT,
            OP_EMITSUM => EMITSUM,
            OP_SELPROD => SELPROD_BASE + SELPROD_TERM * (1u64 << rd_u8(ins, 4)),
            OP_ROWSEL => ROWSEL_BASE + ROWSEL_TERM * n,
            OP_SELSUM => selsum(b, air.set_at[rd_u8(ins, 3) as usize]),
            OP_DOTS => {
                let (m, k) = (rd_u8(ins, 3) as usize, rd_u8(ins, 4) as u64);
                let open = DOTS_TERM + DOTS_TERM_K * k;
                let mut c = DOTS_BASE + DOTS_OUT * k;
                let mut t = 0usize;
                while t < m {
                    let at = 6 + DOTS_TERM_BYTES * t;
                    let gate = rd_u8(ins, at + 6);
                    if gate == 0 {
                        c += open;
                    } else {
                        c += DOTS_SKIP;
                        gated(rd_u16(ins, at + 7), gate, open - DOTS_SKIP);
                    }
                    t += 1;
                }
                c
            }
            OP_LANES => {
                let m = rd_u8(ins, 3) as usize;
                let mut c = LANES_BASE;
                let mut t = 0usize;
                while t < m {
                    let at = 4 + LANES_TERM_BYTES * t;
                    let gate = rd_u8(ins, at + 6);
                    if gate == 0 {
                        c += if rd_u32(ins, at + 2) >= PUB_REF {
                            LANES_TERM_PUB
                        } else {
                            LANES_TERM
                        };
                    } else {
                        c += LANES_SKIP;
                        gated(rd_u16(ins, at + 7), gate, LANES_GATED - LANES_SKIP);
                    }
                    t += 1;
                }
                c
            }
            OP_POS2 => POS2,
            OP_LOGUP => match table_view(b, air.table_at[rd_u8(ins, 3) as usize]) {
                Ok(t) => logup(b, &t, rd_u8(ins, 4) as u64),
                Err(_) => 0,
            },
            _ => 0,
        }
    }

    pub fn instruction_cost(air: &Air, index: u32) -> Option<u64> {
        let code = &air.bytes[air.code_at..air.code_end];
        let mut pc = 0usize;
        let mut i = 0u32;
        while pc < code.len() {
            if i == index {
                return Some(instruction(air, &code[pc..]));
            }
            pc += instr_len(&code[pc..])?;
            i += 1;
        }
        None
    }
}

use solmath_stark_air::air::{instr_len, view};
use solmath_stark_air::cu::{instruction, instruction_cost, instruction_parts};
use solmath_stark_air::validate::validate;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

fn decode_hex(s: &str) -> Vec<u8> {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).unwrap() as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).unwrap() as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn load_tsv_hexes(path: &Path) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let Ok(txt) = fs::read_to_string(path) else {
        return out;
    };
    for line in txt.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if let Some(hex) = cols.iter().find(|c| {
            c.len() >= 8 && c.len() % 2 == 0 && c.bytes().all(|b| b.is_ascii_hexdigit())
        }) {
            out.push(decode_hex(hex));
        }
    }
    out
}

#[test]
fn cu_instruction_differential_oracle() {
    let mut descs: Vec<Vec<u8>> = Vec::new();
    let vec_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    for name in ["agreement.tsv", "active.tsv"] {
        for v in load_tsv_hexes(&vec_root.join(name)) {
            if validate(&v).is_ok() {
                descs.push(v);
            }
        }
    }
    for bin in ["payment.v1", "payment.v2"] {
        if let Ok(b) = fs::read(vec_root.join(bin)) {
            descs.push(b);
        }
    }

    let mut instr_checked = 0usize;
    let mut cost_some = 0usize;
    let mut cost_none = 0usize;
    let mut gated_events = 0usize;
    let mut opcodes_seen: BTreeSet<u8> = BTreeSet::new();

    for bytes in &descs {
        let air = view(bytes).expect("validated desc views");
        let code = &air.bytes[air.code_at..air.code_end];
        let mut pc = 0usize;
        let mut idx = 0u32;
        while pc < code.len() {
            let ins = &code[pc..];
            opcodes_seen.insert(ins[0]);
            let got_i = instruction(&air, ins);
            let want_i = oracle::instruction(&air, ins);
            assert_eq!(got_i, want_i);

            let mut ev_got = Vec::new();
            let mut ev_want = Vec::new();
            let base_got = instruction_parts(&air, ins, &mut |p, g, e| ev_got.push((p, g, e)));
            let base_want =
                oracle::instruction_parts(&air, ins, &mut |p, g, e| ev_want.push((p, g, e)));
            assert_eq!(base_got, base_want);
            assert_eq!(ev_got, ev_want);
            gated_events += ev_got.len();

            if idx < 16 || idx + 4 >= air.n_instr || idx % 17 == 0 {
                let c_got = instruction_cost(&air, idx);
                let c_want = oracle::instruction_cost(&air, idx);
                assert_eq!(c_got, c_want);
                assert!(c_got.is_some());
                cost_some += 1;
            }

            pc += instr_len(ins).expect("valid instr_len");
            idx += 1;
            instr_checked += 1;
        }
        // Out-of-bounds indices must return None identically.
        for oob in [idx, idx + 1, u32::MAX] {
            assert_eq!(instruction_cost(&air, oob), oracle::instruction_cost(&air, oob));
            assert!(instruction_cost(&air, oob).is_none());
            cost_none += 1;
        }

        // Truncated code stream -> None on truncated instruction.
        if code.len() > 2 {
            let mut truncated_air = air;
            truncated_air.code_end = air.code_at + code.len() - 1;
            for q in [0u32, idx.saturating_sub(1), idx] {
                assert_eq!(
                    instruction_cost(&truncated_air, q),
                    oracle::instruction_cost(&truncated_air, q)
                );
            }
        }
    }

    // Synthetic unknown opcode check.
    if let Some(bytes) = descs.first() {
        let air = view(bytes).unwrap();
        for op in [0u8, 0xfe, 0xff] {
            let ins = [op, 0, 0, 0, 0, 0, 0, 0];
            assert_eq!(instruction(&air, &ins), oracle::instruction(&air, &ins));
            let mut g1 = Vec::new();
            let mut g2 = Vec::new();
            assert_eq!(
                instruction_parts(&air, &ins, &mut |p, g, e| g1.push((p, g, e))),
                oracle::instruction_parts(&air, &ins, &mut |p, g, e| g2.push((p, g, e)))
            );
            assert_eq!(g1, g2);
        }
    }

    eprintln!(
        "cu_diff: descs={} instr_checked={} opcodes={} gated_events={} cost_some={} cost_none={}",
        descs.len(),
        instr_checked,
        opcodes_seen.len(),
        gated_events,
        cost_some,
        cost_none
    );
    assert!(instr_checked >= 15_000, "instr_checked={instr_checked}");
    assert!(opcodes_seen.len() >= 20, "opcodes_seen={}", opcodes_seen.len());
    assert!(gated_events > 0);
}
