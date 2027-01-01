"""Emit standalone Rust to transcribe the version-1 payment fixture.

Run from this directory, passing the repository root. Compile the stdout
as Rust 2021 in a capped build scope. The binary prints PaymentData.lean.
Check by comparing that output with the checked-in source.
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
print(part(builder, "#[derive", "fn p8"))
print(builder[builder.index("pub const ZERO:"):])
print(part(payment, "const P:", "pub fn challenges_from_wide"))
print(payment[payment.index("fn poseidon_params()"):])
print(Path(__file__).with_name("payment_emit.rs").read_text())
