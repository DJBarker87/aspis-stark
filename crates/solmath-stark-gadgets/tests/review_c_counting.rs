//! Revealed-vs-random cell counts for the four ready-made circuits at default
//! size (allowlist, claim, preimage, range_check) across interval (default),
//! prefix, and active-runs layouts.

use solmath_stark_circuit::Compiled;
use solmath_stark_gadgets::templates::{
    allowlist, claim, preimage, range_check, AllowlistConfig, ClaimConfig, PreimageConfig, RangeCheckConfig,
};

fn inspect_compiled(label: &str, compiled: &Compiled) {
    let desc = &compiled.desc;
    let cfg = &compiled.config;
    let n = cfg.log_rows as usize;
    let rows = 1usize << n;
    let o = desc.openings.len();
    let k = cfg.ood_points as usize;
    let q = cfg.queries as usize;
    let d = cfg.sumcheck_degree as usize;
    let has_next = desc.openings.iter().any(|op| op.kind == 1);

    let (layout_kind, intervals): (&str, Vec<(u32, u32)>) = if desc.active.is_empty() {
        ("prefix", vec![(0, (rows / 2) as u32)])
    } else if desc.active.len() == 1 && desc.active[0].0 == 0 {
        ("interval", desc.active.clone())
    } else {
        ("runs", desc.active.clone())
    };
    let reserve_next = (layout_kind != "runs" && intervals[0].1 as usize == rows / 2) || has_next;
    let extra = reserve_next as usize;
    let active_rows: usize = intervals.iter().map(|&(a, b)| (b - a) as usize).sum();
    let reserved_rows = intervals.len() * extra;
    let free_cells = rows - active_rows - reserved_rows;

    let n_base = desc.n_base as usize;
    let n_c2 = desc.n_c2 as usize;
    let n_helpers = n_c2.saturating_sub(2);
    let n_uv = 2usize;
    let n_c1 = desc.n_c1 as usize;
    assert_eq!(n_c1, 1);

    let base_rev_m31 = 5 * (o + 1 + k) + 4 * q;
    let helper_rev_f = o + 1 + k + 4 * q;
    let d_sel = n * (d + 1);
    let d_rounds_rev_f = 1 + n * d; // mask_sum (1) + n * d round coeffs
    let d_spare = rows - d_sel;
    let d_spare_rev_f = o + k + 4 * q;
    let uv_cells_f = n_uv * rows;
    let batch_rev_g = 12 + 4 * q + rows / 16; // r0(6) + r1(6) + folded(<=4q) + final(N/16); boundary=0

    assert!(desc.masked, "{label}: expected masked=true");
    assert!(free_cells >= base_rev_m31, "{label}: free {free_cells} < base_rev {base_rev_m31}");
    assert!(d_sel >= d_rounds_rev_f, "{label}: d_sel {d_sel} < d_rounds {d_rounds_rev_f}");
    assert!(d_spare >= d_spare_rev_f, "{label}: d_spare {d_spare} < d_spare_rev {d_spare_rev_f}");

    // Verify per-channel free count >= q (compiler uses identity tau => channel u = row mod 4).
    let mut chan = [0usize; 4];
    for r in 0..rows {
        let occ = intervals.iter().any(|&(a, b)| r >= a as usize && r < b as usize + extra);
        if !occ {
            chan[r & 3] += 1;
        }
    }
    assert_eq!(chan.iter().sum::<usize>(), free_cells);
    for (u, &cnt) in chan.iter().enumerate() {
        assert!(cnt >= q, "{label}: channel {u} has {cnt} < q={q}");
    }

    // Verify at least 5 independent mask weight directions in free rows of [rows - d_sel, rows).
    let width = d + 1;
    let start = rows - d_sel;
    let mut has_const = false;
    let mut dirs = 0usize;
    for r in start..rows {
        let occ = intervals.iter().any(|&(a, b)| r >= a as usize && r < b as usize + extra);
        if occ {
            continue;
        }
        if (r - start) % width == 0 {
            if has_const {
                continue;
            }
            has_const = true;
        }
        dirs += 1;
    }
    assert!(dirs >= 5, "{label}: only {dirs} free mask weight directions");

    eprintln!(
        "{label:22} | {layout_kind:8} | N={rows:4} b={:2} q={q:2} k={k} o={o} d={d:2} | cols={n_base}B+{n_helpers}H+2UV+1D | act={active_rows:3} res={reserved_rows} free={free_cells:3} (chan={chan:?}) | base={free_cells}/{base_rev_m31} M31 | H={free_cells}/{helper_rev_f} F | D_sel={d_sel}/{d_rounds_rev_f} F | D_spare={d_spare}/{d_spare_rev_f} F | UV={uv_cells_f}F vs batch={batch_rev_g}G | proof={}B",
        cfg.log_blowup,
        compiled.report.proof_bytes
    );
}

#[test]
fn ready_made_circuits_default_counting_table() {
    let al = allowlist(AllowlistConfig::default()).expect("allowlist");
    let cl = claim(ClaimConfig::default()).expect("claim");
    let pr = preimage(PreimageConfig::default()).expect("preimage");
    let rc = range_check(RangeCheckConfig::default()).expect("range_check");

    inspect_compiled("allowlist (default)", &al.compiled);
    inspect_compiled("claim (default)", &cl.compiled);
    inspect_compiled("preimage (default)", &pr.compiled);
    inspect_compiled("range_check (default)", &rc.compiled);

    // Also compile each template explicitly in legacy half-trace prefix mode and 2-run mode!
    let al_pre = al.circuit.compile_prefix().expect("allowlist prefix");
    let cl_pre = cl.circuit.compile_prefix().expect("claim prefix");
    let pr_pre = pr.circuit.compile_prefix().expect("preimage prefix");
    let rc_pre = rc.circuit.compile_prefix().expect("range_check prefix");

    inspect_compiled("allowlist (prefix)", &al_pre);
    inspect_compiled("claim (prefix)", &cl_pre);
    inspect_compiled("preimage (prefix)", &pr_pre);
    inspect_compiled("range_check (prefix)", &rc_pre);

    // Verify 2-run compilation on allowlist and claim (with helpers) as well.
    let al_runs = al.circuit.compile_active_runs(&[(0, 336), (352, 920)]).expect("allowlist runs");
    let cl_runs = cl.circuit.compile_active_runs(&[(0, 352), (368, 920)]).expect("claim runs");
    inspect_compiled("allowlist (2-runs)", &al_runs);
    inspect_compiled("claim (2-runs)", &cl_runs);
}
