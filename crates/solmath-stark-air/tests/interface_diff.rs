//! Verbatim-oracle differential tests for `interface::{config_params, stark_config, evaluate_flat}`.
#![cfg(feature = "builder")]

#[cfg(test)]
#[allow(dead_code, clippy::all)]
mod oracle {
    use solmath_stark_air::air::Air;
    use solmath_stark_air::format::*;
    use solmath_stark_air::interface::{ConfigParams, RowOffset};

    pub fn config_params<'a>(air: &Air<'a>) -> ConfigParams<'a> {
        let b = air.bytes;
        let sh = air.sec_start[SEC_SHAPE];
        let pr = air.sec_start[SEC_PROTOCOL];
        let mut points = [RowOffset::Current; MAX_OPEN];
        let mut o = 0usize;
        while o < air.n_open as usize {
            let kind = rd_u8(b, sh + SHAPE_FIXED + 5 * o);
            let param = rd_u32(b, sh + SHAPE_FIXED + 1 + 5 * o);
            points[o] = match kind {
                OPEN_SUCCESSOR => RowOffset::Next,
                OPEN_XOR => RowOffset::Xor(param),
                _ => RowOffset::Current,
            };
            o += 1;
        }
        let mut tau = [0u8; (MAX_LOG_ROWS / 2) as usize];
        let tau_at = sh + SHAPE_FIXED + 5 * air.n_open as usize;
        let mut k = 0usize;
        while k < (air.log_rows / 2) as usize {
            tau[k] = rd_u8(b, tau_at + k);
            k += 1;
        }
        let mut magic = [0u8; 8];
        magic.copy_from_slice(&b[pr + 25..pr + 33]);
        ConfigParams {
            log_rows: air.log_rows,
            base_cols: air.n_base as usize,
            c2_ext_cols: air.n_c2 as usize,
            c1_ext_cols: air.n_c1 as usize,
            points,
            num_points: air.n_open as usize,
            tau,
            pre_c2_challenges: air.pre_c2 as usize,
            post_c2_challenges: air.post_c2 as usize,
            zk_mask_col: if air.zk {
                Some(air.mask_col as usize)
            } else {
                None
            },
            sumcheck_degree: air.sumcheck_degree as usize,
            log_blowup: rd_u8(b, pr) as u32,
            queries: rd_u8(b, pr + 1) as usize,
            query_blocks: rd_u8(b, pr + 2) as usize,
            query_draws: rd_u16(b, pr + 3) as usize,
            ood_points: rd_u8(b, pr + 5) as usize,
            ood_max_attempts: rd_u8(b, pr + 6),
            slot_nodes: [
                rd_u16(b, pr + 17) as usize,
                rd_u16(b, pr + 19) as usize,
                rd_u16(b, pr + 21) as usize,
            ],
            fold_log_arity: [rd_u8(b, pr + 23) as u32, rd_u8(b, pr + 24) as u32],
            magic,
            variant: rd_u8(b, pr + 33),
            seed_domain: &b[air.seed_at..air.seed_at + air.seed_len],
            opening_domain: &b[air.opening_at..air.opening_at + air.opening_len],
        }
    }

    pub fn stark_config<'a>(
        air: &Air<'a>,
        air_binding: solmath_stark::AirBinding,
    ) -> solmath_stark::Config<'a> {
        use solmath_stark::config::{MAX_DIGITS, MAX_POINTS};
        let p = config_params(air);
        let mut points = [solmath_stark::RowOffset::Current; MAX_POINTS];
        let mut i = 0usize;
        while i < p.num_points && i < MAX_POINTS {
            points[i] = match p.points[i] {
                RowOffset::Current => solmath_stark::RowOffset::Current,
                RowOffset::Next => solmath_stark::RowOffset::Next,
                RowOffset::Xor(m) => solmath_stark::RowOffset::Xor(m),
            };
            i += 1;
        }
        let mut tau = [0u8; MAX_DIGITS];
        tau.copy_from_slice(&p.tau[..MAX_DIGITS]);
        solmath_stark::Config {
            log_rows: p.log_rows,
            base_cols: p.base_cols,
            c2_ext_cols: p.c2_ext_cols,
            c1_ext_cols: p.c1_ext_cols,
            points,
            num_points: p.num_points,
            tau,
            pre_c2_challenges: p.pre_c2_challenges,
            post_c2_challenges: p.post_c2_challenges,
            zk: p
                .zk_mask_col
                .map(|mask_col| solmath_stark::ZkLayout { mask_col }),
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
            air_binding,
        }
    }
}

use solmath_stark_air::air::view;
use solmath_stark_air::interface::{air_domains, config_params, stark_config, stark_config_meta, ConfigParams};
use solmath_stark_air::validate::validate;
use std::fs;
use std::path::Path;

fn assert_params_eq(a: &ConfigParams<'_>, b: &ConfigParams<'_>) {
    assert_eq!(a.log_rows, b.log_rows);
    assert_eq!(a.base_cols, b.base_cols);
    assert_eq!(a.c2_ext_cols, b.c2_ext_cols);
    assert_eq!(a.c1_ext_cols, b.c1_ext_cols);
    assert_eq!(a.points, b.points);
    assert_eq!(a.num_points, b.num_points);
    assert_eq!(a.tau, b.tau);
    assert_eq!(a.pre_c2_challenges, b.pre_c2_challenges);
    assert_eq!(a.post_c2_challenges, b.post_c2_challenges);
    assert_eq!(a.zk_mask_col, b.zk_mask_col);
    assert_eq!(a.sumcheck_degree, b.sumcheck_degree);
    assert_eq!(a.log_blowup, b.log_blowup);
    assert_eq!(a.queries, b.queries);
    assert_eq!(a.query_blocks, b.query_blocks);
    assert_eq!(a.query_draws, b.query_draws);
    assert_eq!(a.ood_points, b.ood_points);
    assert_eq!(a.ood_max_attempts, b.ood_max_attempts);
    assert_eq!(a.slot_nodes, b.slot_nodes);
    assert_eq!(a.fold_log_arity, b.fold_log_arity);
    assert_eq!(a.magic, b.magic);
    assert_eq!(a.variant, b.variant);
    assert_eq!(a.seed_domain, b.seed_domain);
    assert_eq!(a.opening_domain, b.opening_domain);
}

fn assert_config_eq(a: &solmath_stark::Config<'_>, b: &solmath_stark::Config<'_>) {
    assert_eq!(a.log_rows, b.log_rows);
    assert_eq!(a.base_cols, b.base_cols);
    assert_eq!(a.c2_ext_cols, b.c2_ext_cols);
    assert_eq!(a.c1_ext_cols, b.c1_ext_cols);
    assert_eq!(a.points, b.points);
    assert_eq!(a.num_points, b.num_points);
    assert_eq!(a.tau, b.tau);
    assert_eq!(a.pre_c2_challenges, b.pre_c2_challenges);
    assert_eq!(a.post_c2_challenges, b.post_c2_challenges);
    assert_eq!(a.zk.map(|z| z.mask_col), b.zk.map(|z| z.mask_col));
    assert_eq!(a.sumcheck_degree, b.sumcheck_degree);
    assert_eq!(a.log_blowup, b.log_blowup);
    assert_eq!(a.queries, b.queries);
    assert_eq!(a.query_blocks, b.query_blocks);
    assert_eq!(a.query_draws, b.query_draws);
    assert_eq!(a.ood_points, b.ood_points);
    assert_eq!(a.ood_max_attempts, b.ood_max_attempts);
    assert_eq!(a.slot_nodes, b.slot_nodes);
    assert_eq!(a.fold_log_arity, b.fold_log_arity);
    assert_eq!(a.magic, b.magic);
    assert_eq!(a.variant, b.variant);
    assert_eq!(a.seed_domain, b.seed_domain);
    assert_eq!(a.opening_domain, b.opening_domain);
    assert_eq!(a.air_binding, b.air_binding);
}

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
fn interface_config_differential_oracle() {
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

    let bindings = [
        solmath_stark::AirBinding::None,
        solmath_stark::AirBinding::Hash([0x42u8; 32]),
    ];
    let mut checked = 0usize;
    for bytes in &descs {
        let air = view(bytes).expect("validated desc views");
        let p_got = config_params(&air);
        let p_want = oracle::config_params(&air);
        assert_params_eq(&p_got, &p_want);
        for binding in bindings {
            let c_got = stark_config(&air, binding);
            let c_want = oracle::stark_config(&air, binding);
            assert_config_eq(&c_got, &c_want);
            assert_eq!(stark_config_meta(&air, binding), c_want.meta());
            assert_eq!(air_domains(&air), (c_want.seed_domain, c_want.opening_domain));
            checked += 1;
        }
    }
    eprintln!(
        "interface_diff: descs={} stark_config_checks={}",
        descs.len(),
        checked
    );
    assert!(descs.len() >= 4_000);
    assert!(checked >= 8_000);
}
