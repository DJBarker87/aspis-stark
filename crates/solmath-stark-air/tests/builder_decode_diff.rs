//! Verbatim-oracle differential test for `builder::decode`.
#![cfg(feature = "builder")]

#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::{view, Error};
    use solmath_stark_air::builder::{
        DeclaredMask, Desc, DotTerm, Entry, Instr, LaneTerm, Opening, Poseidon2Params, Positions,
        Protocol, RowGroup, RowSet, Table, Window,
    };
    use solmath_stark_air::format::*;

    struct Rd<'a> {
        b: &'a [u8],
        at: usize,
        end: usize,
    }

    impl<'a> Rd<'a> {
        fn u8(&mut self) -> Result<u8, Error> {
            if self.at + 1 > self.end {
                return Err(Error::Truncated);
            }
            self.at += 1;
            Ok(self.b[self.at - 1])
        }
        fn u16(&mut self) -> Result<u16, Error> {
            if self.at + 2 > self.end {
                return Err(Error::Truncated);
            }
            self.at += 2;
            Ok(rd_u16(self.b, self.at - 2))
        }
        fn u32(&mut self) -> Result<u32, Error> {
            if self.at + 4 > self.end {
                return Err(Error::Truncated);
            }
            self.at += 4;
            Ok(rd_u32(self.b, self.at - 4))
        }
        fn done(&self) -> Result<(), Error> {
            if self.at == self.end {
                Ok(())
            } else {
                Err(Error::Length)
            }
        }
    }

    fn decode_instr(r: &mut Rd) -> Result<Instr, Error> {
        let op = r.u8()?;
        Ok(match op {
            OP_ADD => Instr::Add { d: r.u16()?, a: r.u16()?, b: r.u16()? },
            OP_SUB => Instr::Sub { d: r.u16()?, a: r.u16()?, b: r.u16()? },
            OP_MUL => Instr::Mul { d: r.u16()?, a: r.u16()?, b: r.u16()? },
            OP_SQR => Instr::Sqr { d: r.u16()?, a: r.u16()? },
            OP_SQSUB => Instr::SqSub { d: r.u16()?, a: r.u16()? },
            OP_MULC => Instr::MulC { d: r.u16()?, a: r.u16()?, k: r.u32()? },
            OP_ADDC => Instr::AddC { d: r.u16()?, a: r.u16()?, k: r.u32()? },
            OP_FMA => Instr::Fma { d: r.u16()?, a: r.u16()?, b: r.u16()?, c: r.u16()? },
            OP_PACK4 => Instr::Pack4 { d: r.u16()?, v: [r.u16()?, r.u16()?, r.u16()?, r.u16()?] },
            OP_PMA => Instr::Pma {
                d: r.u16()?,
                acc: r.u16()?,
                s: r.u16()?,
                v: [r.u16()?, r.u16()?, r.u16()?, r.u16()?],
            },
            OP_SUM => {
                let d = r.u16()?;
                let m = r.u8()?;
                let mut v = Vec::new();
                for _ in 0..m {
                    v.push(r.u16()?);
                }
                Instr::Sum { d, r: v }
            }
            OP_LINC => {
                let d = r.u16()?;
                let m = r.u8()?;
                let mut v = Vec::new();
                for _ in 0..m {
                    v.push((r.u16()?, r.u32()?));
                }
                Instr::Linc { d, t: v }
            }
            OP_LDCOL => Instr::LdCol { d: r.u16()?, col: r.u16()?, open: r.u8()? },
            OP_LDCOLS => Instr::LdCols { d: r.u16()?, col: r.u16()?, m: r.u16()?, open: r.u8()? },
            OP_LDPUB => Instr::LdPub { d: r.u16()?, p: r.u16()? },
            OP_LDCH => Instr::LdCh { d: r.u16()?, i: r.u16()? },
            OP_LDCHS => Instr::LdChs { d: r.u16()?, i: r.u16()?, m: r.u16()? },
            OP_LDK => Instr::LdK { d: r.u16()?, k: r.u32()? },
            OP_MULP => Instr::MulP { d: r.u16()?, a: r.u16()?, p: r.u16()? },
            OP_SEL => Instr::Sel { d: r.u16()?, p: r.u16()?, a: r.u16()?, b: r.u16()? },
            OP_EMIT => Instr::Emit { a: r.u16()? },
            OP_EMITSUM => Instr::EmitSum { a: r.u16()? },
            OP_SELPROD => Instr::SelProd { d: r.u16()?, first: r.u8()?, len: r.u8()? },
            OP_ROWSEL => Instr::RowSel { d: r.u16()?, row: r.u32()? },
            OP_SELSUM => Instr::SelSum { d: r.u16()?, set: r.u8()?, hi: r.u16()?, lo: r.u16()? },
            OP_DOTS => {
                let d = r.u16()?;
                let m = r.u8()?;
                let k = r.u8()?;
                let flags = r.u8()?;
                let mut t = Vec::new();
                for _ in 0..m {
                    t.push(DotTerm { src: r.u16()?, br: r.u32()?, gate: r.u8()?, gate_pub: r.u16()? });
                }
                Instr::Dots { d, k, flags, t }
            }
            OP_LANES => {
                let d = r.u16()?;
                let m = r.u8()?;
                let mut t = Vec::new();
                for _ in 0..m {
                    t.push(LaneTerm { r: r.u16()?, sr: r.u32()?, gate: r.u8()?, gate_pub: r.u16()? });
                }
                Instr::Lanes { d, t }
            }
            OP_POS2 => Instr::Pos2 {
                d: r.u16()?,
                z: r.u16()?,
                s: r.u16()?,
                x: r.u16()?,
                u: r.u16()?,
                blk: r.u16()?,
                loc: r.u16()?,
                rate: r.u8()?,
            },
            OP_LOGUP => {
                let d = r.u16()?;
                let tbl = r.u8()?;
                let k = r.u8()?;
                let z = r.u16()?;
                let hi = r.u16()?;
                let lo = r.u16()?;
                let act = r.u16()?;
                let mut lch = Vec::new();
                for _ in 0..k {
                    lch.push((r.u16()?, r.u16()?, r.u16()?));
                }
                Instr::LogUp { d, tbl, z, hi, lo, act, lch }
            }
            _ => return Err(Error::Opcode),
        })
    }

    pub fn decode(b: &[u8]) -> Result<Desc, Error> {
        let air = view(b)?;
        let sec = |s: usize| Rd { b, at: air.sec_start[s], end: air.sec_start[s] + air.sec_len[s] };
        let mut r = sec(SEC_SHAPE);
        let log_rows = r.u8()?;
        let n_base = r.u16()?;
        let n_c2 = r.u16()?;
        let n_c1 = r.u16()?;
        let n_open = r.u8()?;
        let mut openings = Vec::new();
        for _ in 0..n_open {
            openings.push(Opening { kind: r.u8()?, param: r.u32()? });
        }
        let mut tau = Vec::new();
        for _ in 0..log_rows / 2 {
            tau.push(r.u8()?);
        }
        let declared = if air.declared() {
            if !(8..=16).contains(&log_rows) {
                return Err(Error::Masking);
            }
            let kind = r.u8()?;
            let mut words = Vec::new();
            for _ in 0..r.u8()? {
                words.push(r.u16()?);
            }
            let mut boundary = Vec::new();
            for _ in 0..1usize << (log_rows - 4) {
                boundary.push(*words.get(r.u8()? as usize).ok_or(Error::Masking)?);
            }
            let positions = match kind {
                0 => {
                    let mut pairs = Vec::new();
                    while r.at < r.end {
                        pairs.push((r.u16()?, r.u16()?, r.u8()?));
                    }
                    Positions::Pairs(pairs)
                }
                1 => {
                    let mut js = Vec::new();
                    while r.at < r.end {
                        js.push(r.u16()?);
                    }
                    Positions::Table(js)
                }
                _ => return Err(Error::Masking),
            };
            Some(DeclaredMask { positions, boundary })
        } else {
            None
        };
        let mut active = Vec::new();
        if air.flags & FLAG_INTERVAL as u32 != 0 {
            active.push((0, r.u32()?));
        } else if air.flags & FLAG_ACTIVE_RUNS as u32 != 0 {
            while r.at < r.end {
                active.push((r.u32()?, r.u32()?));
            }
        }
        r.done()?;
        let mut r = sec(SEC_PROTOCOL);
        let log_blowup = r.u8()?;
        let queries = r.u8()?;
        let query_blocks = r.u8()?;
        let query_draws = r.u16()?;
        let ood_points = r.u8()?;
        let ood_max_attempts = r.u8()?;
        let sumcheck_degree = r.u8()?;
        let pre_c2 = r.u8()?;
        let post_c2 = r.u8()?;
        let zk_flag = r.u8()?;
        let mask = r.u16()?;
        let zk = match zk_flag {
            0 if mask == 0 => None,
            1 => Some(mask),
            _ => return Err(Error::Protocol),
        };
        let zc = r.u16()?;
        let theta = r.u16()?;
        let slot_nodes = [r.u16()?, r.u16()?, r.u16()?];
        let fold_log_arity = [r.u8()?, r.u8()?];
        let mut magic = [0u8; 8];
        for m in magic.iter_mut() {
            *m = r.u8()?;
        }
        let variant = r.u8()?;
        let lanes = r.u16()?;
        let helpers = r.u16()?;
        let links = r.u16()?;
        let link_degree = r.u8()?;
        let sl = r.u16()?;
        let mut seed_domain = Vec::new();
        for _ in 0..sl {
            seed_domain.push(r.u8()?);
        }
        let ol = r.u16()?;
        let mut opening_domain = Vec::new();
        for _ in 0..ol {
            opening_domain.push(r.u8()?);
        }
        r.done()?;
        let protocol = Protocol {
            log_blowup,
            queries,
            query_blocks,
            query_draws,
            ood_points,
            ood_max_attempts,
            sumcheck_degree,
            pre_c2,
            post_c2,
            zk,
            zc,
            theta,
            slot_nodes,
            fold_log_arity,
            magic,
            variant,
            lanes,
            helpers,
            links,
            link_degree,
            seed_domain,
            opening_domain,
        };
        let mut r = sec(SEC_PUBLIC);
        let n_pub = r.u16()?;
        let mut pub_types = Vec::new();
        for _ in 0..n_pub {
            pub_types.push(r.u8()?);
        }
        r.done()?;
        let mut r = sec(SEC_CONST);
        let n_const = r.u16()?;
        let mut consts = Vec::new();
        for _ in 0..n_const {
            consts.push(r.u32()?);
        }
        r.done()?;
        let mut r = sec(SEC_POSEIDON);
        let present = r.u8()?;
        let poseidon = if present == 1 {
            let mut pp = Poseidon2Params {
                rc_initial: [[0; 24]; 4],
                rc_final: [[0; 24]; 4],
                rc_internal: [0; 22],
                shifts: [0; 23],
            };
            for row in pp.rc_initial.iter_mut() {
                for c in row.iter_mut() {
                    *c = r.u32()?;
                }
            }
            for row in pp.rc_final.iter_mut() {
                for c in row.iter_mut() {
                    *c = r.u32()?;
                }
            }
            for c in pp.rc_internal.iter_mut() {
                *c = r.u32()?;
            }
            for s in pp.shifts.iter_mut() {
                *s = r.u8()?;
            }
            Some(pp)
        } else if present == 0 {
            None
        } else {
            return Err(Error::Poseidon);
        };
        r.done()?;
        let mut r = sec(SEC_ROWSETS);
        let n_sets = r.u8()?;
        let mut rowsets = Vec::new();
        for _ in 0..n_sets {
            let nl = r.u8()?;
            let ng = r.u8()?;
            let mut groups = Vec::new();
            for _ in 0..ng {
                let nlo = r.u8()?;
                let mut lo = Vec::new();
                for _ in 0..nlo {
                    lo.push(r.u8()?);
                }
                let nhi = r.u16()?;
                let mut hi = Vec::new();
                for _ in 0..nhi {
                    hi.push(r.u16()?);
                }
                groups.push(RowGroup { lo, hi });
            }
            rowsets.push(RowSet { nl, groups });
        }
        r.done()?;
        let mut r = sec(SEC_LOGUP);
        let n_tables = r.u8()?;
        let mut tables = Vec::new();
        for _ in 0..n_tables {
            let n_p = r.u8()?;
            let n_c = r.u8()?;
            let nl = r.u8()?;
            let n_lanes = r.u8()?;
            let tag_base = r.u32()?;
            let nw = r.u8()?;
            let mut windows = Vec::new();
            for _ in 0..nw {
                let kind = r.u8()?;
                let a = r.u8()?;
                let c = r.u8()?;
                windows.push(match kind {
                    WINDOW_DIRECT => Window::Direct { start: a, len: c },
                    WINDOW_CONCAT => Window::Concat { a, b: c },
                    _ => return Err(Error::LogUp),
                });
            }
            let ne = r.u16()?;
            let mut entries = Vec::new();
            if air.flags & FLAG_RUNS as u32 != 0 {
                let n_runs = r.u16()?;
                for _ in 0..n_runs {
                    let side = r.u8()?;
                    let lo = r.u8()?;
                    let window = r.u8()?;
                    let cond = r.u8()?;
                    let cond_pub = r.u16()?;
                    let count = r.u16()?;
                    for _ in 0..count {
                        let block = r.u16()?;
                        let tag_delta = r.u32()?;
                        entries.push(Entry { side, block, lo, tag_delta, window, cond, cond_pub });
                    }
                }
                if entries.len() != ne as usize {
                    return Err(Error::LogUp);
                }
                entries.sort_by_key(|e| (e.side, e.lo, e.block));
            } else {
                for _ in 0..ne {
                    entries.push(Entry {
                        side: r.u8()?,
                        block: r.u16()?,
                        lo: r.u8()?,
                        tag_delta: r.u32()?,
                        window: r.u8()?,
                        cond: r.u8()?,
                        cond_pub: r.u16()?,
                    });
                }
            }
            tables.push(Table { n_p, n_c, nl, n_lanes, tag_base, windows, entries });
        }
        r.done()?;
        let mut r = sec(SEC_PROGRAM);
        let n_regs = r.u16()?;
        let n_instr = r.u16()?;
        let mut program = Vec::new();
        for _ in 0..n_instr {
            program.push(decode_instr(&mut r)?);
        }
        r.done()?;
        Ok(Desc {
            version: air.version as u16,
            declared,
            masked: air.masked,
            active,
            runs: air.flags & FLAG_RUNS as u32 != 0,
            log_rows,
            n_base,
            n_c2,
            n_c1,
            openings,
            tau,
            protocol,
            pub_types,
            consts,
            poseidon,
            rowsets,
            tables,
            n_regs,
            program,
        })
    }
}

use solmath_stark_air::builder::decode;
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
fn builder_decode_differential_oracle() {
    let vec_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/v2/starkgen/StarkGen/Bytecode/vectors");
    let mut inputs: Vec<Vec<u8>> = Vec::new();
    for name in ["agreement.tsv", "active.tsv"] {
        inputs.extend(load_tsv_hexes(&vec_root.join(name)));
    }
    for bin in ["payment.v1", "payment.v2"] {
        if let Ok(b) = fs::read(vec_root.join(bin)) {
            // Also test deterministic truncations and single-byte flips of real descriptions.
            for cut in [0usize, 16, 48, b.len() / 2, b.len() - 1] {
                if cut < b.len() {
                    inputs.push(b[..cut].to_vec());
                }
            }
            for step in (0..b.len()).step_by(37) {
                let mut m = b.clone();
                m[step] ^= 0x55;
                inputs.push(m);
            }
            inputs.push(b);
        }
    }
    let mut ok_count = 0usize;
    let mut err_count = 0usize;
    for bytes in &inputs {
        let got = decode(bytes);
        let want = oracle::decode(bytes);
        assert_eq!(got, want, "builder::decode mismatch on len={}", bytes.len());
        if got.is_ok() {
            ok_count += 1;
        } else {
            err_count += 1;
        }
    }
    eprintln!(
        "builder_decode_diff: total={} ok={} err={}",
        inputs.len(),
        ok_count,
        err_count
    );
    assert!(inputs.len() >= 7_000);
    assert!(ok_count >= 6_000);
    assert!(err_count >= 300);
}
