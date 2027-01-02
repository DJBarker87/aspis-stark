// Integration test in an export of aspis-stark-prover with the two frozen
// descriptions in its crate root. Compare the inputs of two independent calls.
use aspis_stark::{
    field::{QuinticCirclePoint, F},
    layout::Layout,
    transcript::sample_ood,
    AirBinding, Digest32,
};
use aspis_stark_air::{register, stark_config, view};
use aspis_stark_prover::{commit::salt_at, Sha256};
use std::cell::RefCell;

#[derive(Clone, Copy)]
struct Record<'a>(&'a RefCell<Vec<Vec<u8>>>);

impl Digest32 for Record<'_> {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        self.0.borrow_mut().push(parts.concat());
        Sha256.digest(parts)
    }
}

fn check(bytes: &[u8]) {
    register(bytes).unwrap();
    let air = view(bytes).unwrap();
    assert!(!air.masked && !air.declared());
    let cfg = stark_config(&air, AirBinding::Hash(Sha256.digest(&[bytes])));
    cfg.validate().unwrap();
    assert_eq!((cfg.ood_points, cfg.ood_max_attempts), (3, 16));
    assert_eq!(cfg.tree_levels(), 21);
    assert_eq!(cfg.opening_domain.first(), Some(&0x55));
    let lay = Layout::new(&cfg);
    let (tag, len) = lay.row_shape(&cfg, lay.claims_row).unwrap();
    let mut record = vec![tag];
    record.extend_from_slice(&(len as u32).to_le_bytes());
    record.resize(5 + len, 0);
    let mut points = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let log = RefCell::new(Vec::new());
    let hash = Record(&log);
    let next = sample_ood(&cfg, [0; 32], lay.claims_row as u8, &record, hash, &mut points).unwrap();
    let calls = log.take();
    assert_eq!(calls.len(), 5);
    let absorbed = Sha256.digest(&[&calls[0]]);
    for j in 0..3 {
        assert_eq!(calls[j + 1], [&absorbed[..], &[1, j as u8, 0]].concat());
    }
    assert_eq!(calls[4], [&absorbed[..], &[2, 0, 0, 0]].concat());

    // Explicit salt seeds are free inputs for these descriptions. Supply
    // the same 32 bytes to salt_at as the sampler used for the advance.
    let salt = salt_at(hash, &absorbed, 2);
    assert_eq!(log.take(), vec![calls[4].clone()]);
    assert_eq!(salt, next);
    println!("{} bytes, registered, variant {}, OOD advance = salt input (36 bytes)", bytes.len(), cfg.variant);
}

#[test]
fn payment_v1() {
    check(include_bytes!("../payment.v1"));
}

#[test]
fn payment_v2() {
    check(include_bytes!("../payment.v2"));
}
