"""Reproduce declared_payment(false) from the frozen v2 vector and decoded suffix."""
from hashlib import sha256
from pathlib import Path
from re import findall, search
from struct import pack, pack_into, unpack_from

root = Path(__file__).resolve().parent
air = bytearray((root / "vectors/payment.v2").read_bytes())
source = (root / "DeclaredPayment.lean").read_text()
assert unpack_from("<HHII", air, 8) == (2, 6, 8967, 28)
words, groups = [
    list(map(int, search(name + r" := \[([0-9,\s]+)\]", source)[1].split(",")))
    for name in ["words", "groups"]
]
pairs = [tuple(map(int, x)) for x in findall(r"⟨(\d+),(\d+),(\d+)⟩",
         source.split("positions := .pairs")[1].split("]")[0])]
suffix = (bytes([0, len(words)]) + pack(f"<{len(words)}H", *words) + bytes(groups)
          + b"".join(pack("<HHB", *r) for r in pairs))
air[76:76] = suffix
pack_into("<HII", air, 10, 6 | 32, len(air), 28 + len(suffix))
digest = sha256(air).hexdigest()
assert len(air) == 9067
assert digest == "01742ba47002e98d0dc0879b7c82b09210f41c557a2685493eab1445a975737f"
print(len(air), digest)
