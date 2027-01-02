//! Differential test of the description mirror: on random mutations of valid descriptions
//! (fixed seed), `explain_description` predicts exactly the error variant that
//! `solmath_stark_air::validate` and `register` return.

mod common;
mod descs;
use solmath_stark_explain::explain_description;
use common::Rng;

fn check(bytes: &[u8], what: &str) -> (bool, bool) {
    let mut bad = false;
    for reg in [false, true] {
        let r = explain_description(bytes, reg);
        let want = if reg { solmath_stark_air::register(bytes) } else { solmath_stark_air::validate(bytes) };
        assert_eq!(r.accepted, want.is_ok(), "{what}");
        if !r.consistent {
            eprintln!("MISMATCH {what} reg={reg}: reference {:?}\n{}", want.err(), r.to_text());
            bad = true;
        }
        if let Some(f) = &r.failure {
            assert!(!f.cause.contains("not located"), "{what}: {}", r.to_text());
        }
    }
    (bad, solmath_stark_air::validate(bytes).is_ok())
}

#[test]
fn mutations_predict_the_validator_variant() {
    let mut rng = Rng(0x5eed_0001);
    let mut mismatches = 0;
    let mut total = 0;
    let mut valid = 0;
    for (name, base) in descs::corpus() {
        assert!(solmath_stark_air::validate(&base).is_ok(), "{name}");
        for i in 0..4000 {
            let mut b = base.clone();
            let kind = rng.below(10);
            match kind {
                0..=4 => {
                    // One bit flip.
                    let at = rng.below(b.len());
                    b[at] ^= 1 << rng.below(8);
                }
                5 | 6 => {
                    // One byte set to a small or boundary value.
                    let at = rng.below(b.len());
                    b[at] = [0u8, 1, 2, 3, 0xff, 0x7f, 0x80, 24, 64, 255][rng.below(10)];
                }
                7 => {
                    // A byte set inside the program (most instruction rules live there).
                    let at = b.len() - 1 - rng.below(b.len().min(400));
                    b[at] = rng.next() as u8;
                }
                8 => {
                    // Truncation.
                    let l = rng.below(b.len());
                    b.truncate(l);
                }
                _ => {
                    // Two flips.
                    for _ in 0..2 {
                        let at = rng.below(b.len());
                        b[at] ^= 1 << rng.below(8);
                    }
                }
            }
            let (bad, ok) = check(&b, &format!("{name} mutation {i} kind {kind}"));
            mismatches += bad as usize;
            valid += ok as usize;
            total += 1;
        }
    }
    eprintln!("{total} mutations, {valid} still valid, {mismatches} mismatches");
    assert_eq!(mismatches, 0);
}
