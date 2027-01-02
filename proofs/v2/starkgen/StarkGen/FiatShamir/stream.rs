// Integration test in aspis-stark-air with payment.v1 and payment.v2 in the crate root.
use aspis_stark::{
    field::{QuinticCirclePoint, F},
    layout::Layout,
    transcript::{sample_ood, Transcript},
    AirBinding, Digest32,
};
use aspis_stark_air::{register, stark_config, view};
use sha2::{Digest, Sha256};
use std::cell::RefCell;

#[derive(Clone, Copy)]
struct Record<'a>(&'a RefCell<Vec<Vec<u8>>>);

impl Digest32 for Record<'_> {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let bytes = parts.concat();
        let answer = Sha256::digest(&bytes).into();
        self.0.borrow_mut().push(bytes);
        answer
    }
}

fn check(bytes: &[u8]) {
    register(bytes).unwrap();
    let air = view(bytes).unwrap();
    let cfg = stark_config(&air, AirBinding::Hash(Sha256::digest(bytes).into()));
    cfg.validate().unwrap();
    let lay = Layout::new(&cfg);
    assert_eq!((cfg.ood_points, cfg.ood_max_attempts, lay.cols), (3, 16, 30));
    assert_eq!(lay.claims_row, 27);

    let (tag, len) = lay.row_shape(&cfg, lay.claims_row).unwrap();
    let mut record = vec![tag];
    record.extend_from_slice(&(len as u32).to_le_bytes());
    record.resize(5 + len, 0);
    let mut points = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let log = RefCell::new(Vec::new());
    let hash = Record(&log);
    let next = sample_ood(&cfg, [0; 32], 27, &record, hash, &mut points).unwrap();
    let ood = log.take();
    let mut t = Transcript::new(hash, next, cfg.opening_domain, cfg.variant);
    let init = log.take();
    assert_eq!(init[0].len(), 66);
    assert_eq!(init[0][0], 0x55);
    let payload = vec![0; lay.off_inactive - lay.off_ood];
    t.sample_affine_g(30, &payload, lay.cols).unwrap();
    let affine = log.take();

    // Keep the true SHA-256 states and compare the two suffixes separately.
    assert_eq!((ood[0].len(), affine[0].len()), (2439, 1838));
    assert_eq!(&ood[0][32..34], &[0, 160 + 27]);
    assert_eq!(&affine[0][32..34], &[0, 160 + 30]);
    assert_eq!(ood.len(), 5); // All three candidates accepted on the first try.
    assert_eq!(affine.len(), 1 + 2 * (lay.cols - 1) + 1);
    for j in 1..cfg.ood_points {
        let candidate = &ood[1 + j];
        let component = &affine[1 + 2 * (j - 1)];
        assert_eq!(&candidate[..32], &Sha256::digest(&ood[0])[..]);
        assert_eq!(&component[..32], &Sha256::digest(&affine[0])[..]);
        assert_eq!(&candidate[32..], &[1, j as u8, 0]);
        assert_eq!(&candidate[32..], &component[32..]);
        assert_ne!(candidate, component);
    }
    println!("{} bytes, registered, rows 27 and 30, common suffixes [1,1,0] and [1,2,0], distinct states", bytes.len());
}

#[test]
fn payment_v1() {
    check(include_bytes!("../payment.v1"));
}

#[test]
fn payment_v2() {
    check(include_bytes!("../payment.v2"));
}
