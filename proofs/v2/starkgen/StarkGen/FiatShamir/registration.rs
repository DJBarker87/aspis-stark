// Run as an example with the builder feature at the Rust revision in README.md.
use aspis_stark::{transcript::Transcript, AirBinding, Digest32};
use aspis_stark_air::{builder, register, stark_config, view};

// Inspect the concatenation at Transcript::new. No hash value is needed.
#[derive(Clone, Copy)]
struct CheckInput<'a>(&'a [u8]);

impl Digest32 for CheckInput<'_> {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        assert_eq!(parts.concat(), self.0);
        [0; 32]
    }
}

fn main() {
    for path in std::env::args().skip(1) {
        let bytes = std::fs::read(path).unwrap();
        register(&bytes).unwrap();
        let mut desc = builder::decode(&bytes).unwrap();
        assert_eq!(builder::encode(&desc), bytes);
        let domain = &mut desc.protocol.opening_domain;
        domain.resize(33, 0);
        domain[..2].copy_from_slice(&[0x52, 2]);
        let changed = builder::encode(&desc);
        register(&changed).unwrap();
        let air = view(&changed).unwrap();
        let cfg = stark_config(&air, AirBinding::Hash([0; 32]));
        cfg.validate().unwrap();
        let state = [0x31; 32];
        let mut left = [0; 32];
        left[..31].copy_from_slice(&cfg.opening_domain[2..]);
        left[31] = cfg.variant;
        let parent = [&[0x52, 2][..], &left, &state].concat();
        Transcript::new(CheckInput(&parent), state, cfg.opening_domain, cfg.variant);
        println!("{} -> {} bytes, variant {}, registered, parent input matches ({} bytes)",
            bytes.len(), changed.len(), cfg.variant, parent.len());
    }
}
