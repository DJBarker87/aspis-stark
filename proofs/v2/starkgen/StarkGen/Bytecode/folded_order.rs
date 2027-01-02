//! Place in aspis-stark-prover/src/bin in the pinned export. Use one CPU
//! so commit_folded visits leaf indices in ascending order.
use aspis_stark::Digest32;
use aspis_stark_air::{builder::encode, register};
use aspis_stark_prover::{
    air::{prove_air, AirRandomness},
    commit::{FOLDED_LEAF_BYTES, FOLDED_TAG},
    demo::{fib_trace, masked_fib, pub_bytes},
    Sha256,
};
use std::sync::{Mutex, OnceLock};

const CHECK: usize = 513;
type Word = [u8; 32];
type Leaf = (Word, [u8; FOLDED_LEAF_BYTES]);

#[derive(Default)]
struct Record {
    absorbed: OnceLock<Word>,
    first: Mutex<Vec<Leaf>>,
    edits: Mutex<usize>,
}

#[derive(Clone, Copy)]
struct Trace<'a> {
    log: &'a Record,
    replace: Option<[u8; 34]>,
}

impl Digest32 for Trace<'_> {
    fn digest(&self, parts: &[&[u8]]) -> Word {
        let mut out = Sha256.digest(parts);
        if let Some(key) = self.replace {
            if parts.iter().map(|p| p.len()).sum::<usize>() == key.len()
                && parts.iter().flat_map(|p| p.iter()).eq(key.iter())
            {
                out[0] ^= 1;
                *self.log.edits.lock().unwrap() += 1;
            }
        }
        match parts {
            [header, payload]
                if header.len() == 38
                    && header[32..34] == [0, 160 + 32]
                    && payload.len() == 240 =>
            {
                self.log.absorbed.set(out).unwrap();
            }
            [tag, payload, salt] if *tag == [0x10, FOLDED_TAG] => {
                assert!(self.log.absorbed.get().is_some());
                let mut leaves = self.log.first.lock().unwrap();
                if leaves.len() < CHECK {
                    leaves.push(((*salt).try_into().unwrap(), (*payload).try_into().unwrap()));
                }
            }
            _ => {}
        }
        out
    }
}

fn main() {
    assert_eq!(std::thread::available_parallelism().unwrap().get(), 1);
    let mut d = masked_fib(10, 13, 21);
    let bytes = encode(&d);
    register(&bytes).unwrap();
    println!(
        "masked_fib(10,13,21) registered, AIR digest {:02x?}",
        Sha256.digest(&[&bytes])
    );
    let (mut base, inputs) = fib_trace(9, 2, 3);
    for col in &mut base {
        col.resize(1024, 0);
    }
    let public = pub_bytes(&inputs);
    let run = |log: &Record, replace| {
        let hash = Trace { log, replace };
        let (proof, _) = prove_air(
            &bytes,
            &[&public],
            &base,
            &[],
            &AirRandomness::Seed([9; 32]),
            false,
            hash,
        )
        .unwrap();
        println!(
            "published {} bytes, changed reads {}",
            proof.len(),
            log.edits.lock().unwrap()
        );
    };
    let a = Record::default();
    run(&a, None);
    let mut address = [0u8; 34];
    address[..32].copy_from_slice(a.absorbed.get().unwrap());
    address[32..].copy_from_slice(&[1, 0]);
    let b = Record::default();
    run(&b, Some(address));
    assert_eq!(a.absorbed.get(), b.absorbed.get());
    assert_eq!(*b.edits.lock().unwrap(), 1);
    let x = a.first.into_inner().unwrap();
    let y = b.first.into_inner().unwrap();
    assert_eq!((x.len(), y.len()), (CHECK, CHECK));
    for ((salt, p), (other, q)) in x.iter().zip(&y) {
        assert_eq!(salt, other);
        assert_ne!(p, q);
    }
    let count = x
        .iter()
        .map(|(salt, _)| salt)
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    assert_eq!(count, CHECK);
    println!("{CHECK} distinct salts matched in order, all {CHECK} folded payloads changed");

    d.protocol.opening_domain.push(b'2');
    assert_eq!(d.protocol.opening_domain.len(), 25);
    register(&encode(&d)).unwrap();
    println!("25-byte opening domain registered");
    d.protocol.opening_domain.pop();
    d.protocol.ood_points = 3;
    register(&encode(&d)).unwrap();
    println!("three OOD points registered");
}
