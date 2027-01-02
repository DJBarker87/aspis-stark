"""Extract the two Rust payment vectors from ee499bb2e60.

Pass a tree exported from that revision. Compile stdout with rustc --edition=2021
-O and run in an empty directory. The two calls to encode are the calls in
aspis-stark-air-payment-tests/tests/payment_diff.rs::payment_air_is_valid.
"""
import sys
from pathlib import Path

root = Path(sys.argv[1]) / "crates"
air = root / "aspis-stark-air/src"
stmt = root / "aspis-statement/src"
builder = (air / "builder.rs").read_text()
payment = (root / "aspis-stark-air-payment-tests/tests/payment/mod.rs").read_text()
copy = (stmt / "pool_v1/f5w24_copy.rs").read_text()
poseidon = (stmt / "poseidon24.rs").read_text()


def part(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


print("#![allow(dead_code)]")
print("#[derive(Clone, Copy)] pub struct M31(u32);")
print(part(poseidon, "pub const POSEIDON24_WIDTH", "#[inline]"))
for line in (poseidon + "\n" + (stmt / "poseidon2.rs").read_text()).splitlines():
    if line.startswith(tuple("pub const " + name + ":" for name in (
            "OWNER_TWEAK", "DOMAIN_CHANGE_SALT", "DOMAIN_RECIPIENT_SALT",
            "AUTH_DOMAIN", "MERKLE_NODE_COMPRESSION_V3_TWEAK"))):
        print(line)
print(part(copy, "pub const COPY_LINKS_24_COUNT", "pub const INACTIVE_ROW_GROUPS"))
print(part(copy, "pub struct CopyLink24", "\n];") + "\n];")
print(part((air / "format.rs").read_text(), "pub const MAGIC", "#[inline"))
air_rs = (air / "air.rs").read_text()
print("extern crate alloc; mod air { use super::*; #[derive(Clone, Copy)]")
print(part(air_rs, "pub struct EntryRec", "/// The entries of a table"))
print(part(air_rs, "pub fn compile_runs", "/// Byte length of the row set"))
print("} mod builder { use super::*;")
print(part(builder, "#[derive", "struct Rd"))
print(builder[builder.index("pub const ZERO:"):])
print("} use builder::*;")
print(part(payment, "const P:", "pub fn challenges_from_wide"))
print(part(payment, "fn poseidon_params()", "/// The same 64 payment blocks"))
print(payment[payment.index("fn payment_air_uncounted("):])
print("""
fn main() {
    let v1 = payment_air_v1();
    let v2 = payment_air();
    assert_eq!(encode(&v1.to_v2()), encode(&v2));
    for (path,d) in [("payment.v1",v1),("payment.v2",v2)] {
        std::fs::write(path,encode(&d)).unwrap();
        for ins in d.program { println!("{path} {ins:?}"); }
    }
}
""")
