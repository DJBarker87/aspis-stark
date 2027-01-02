"""Rebuild the five walks from the Wire dump in FixtureHints.lean."""
from argparse import ArgumentParser
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
parser = ArgumentParser()
parser.add_argument("log", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
sizes = {"preimage": 53, "chain": 173, "allowlist": 167, "claim": 219, "range_check": 289}


def join(xs):
    while len(xs) > 1:
        xs = [f"(Cert.join {xs[i]} {xs[i+1]})" if i+1 < len(xs) else xs[i]
              for i in range(0, len(xs), 2)]
    return xs[0]


def emit(name, body):
    path = here / (name + ".lean")
    if args.check:
        if body != path.read_text():
            raise SystemExit(f"stale {path.name}")
    else:
        path.write_text(body)


def walk(name, fields, ops, hints):
    n = sizes[name]
    assert len(ops) == len(hints) == n
    ns = "".join(s.title() for s in name.split("_"))
    mod = "Fixture" + ns
    digest = sha256((here / "fixtures" / name).read_bytes()).hexdigest()
    lines = ["import StarkGen.Bytecode.WalkCertificate", "import StarkGen.Bytecode.PaymentData",
             "", f"-- make_fixtures.py from {name}, SHA-256 {digest}",
             "open StarkGen.Bytecode", f"namespace StarkGen.FiatShamir.Discharge.Fixtures.{ns}",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 1500000", ""]
    for i, op in enumerate(ops, 1):
        lines.append(f"def op{i} : Instr := {op}")
    lines += ["", "def d : Description where", "  poseidon := some Payment.params"]
    lines.extend("  " + k + " := " + v for k, v in fields.items())
    chunks = [", ".join("op" + str(i) for i in range(lo, min(lo+10,n+1)))
              for lo in range(1, n+1, 10)]
    lines += ["  code := [" + ",\n    ".join(chunks) + "]", ""]
    prev = "Cert.start"
    for i, (op, hint) in enumerate(zip(ops, hints), 1):
        r, clean, values = hint.split(" ", 2)
        rows = literal_eval(values)
        assert all(len(row) == 10 for row in rows)
        if len(rows) > 1 and all(row == rows[0] for row in rows):
            values = f"List.replicate {len(rows)} {rows[0]}"
        if op.startswith((".pos2", ".logup", ".selsum", ".dots", ".selprod")):
            lines.append(f"-- {op.split()[0][1:]} block")
        lines += [f"def hint{i} : Cert.Hint := ⟨{r}, {values}, {clean}⟩",
                  f"def s{i} := Cert.save (Cert.next d {prev} op{i}) hint{i}",
                  f"theorem check{i} : Cert.Covers d {prev} [op{i}] s{i} :=",
                  f"  Cert.certify d {prev} op{i} hint{i} (Eq.refl true)", ""]
        prev = f"s{i}"
    blocks = []
    for lo in range(1, n+1, 24):
        hi = min(n, lo+23)
        left = "Cert.start" if lo == 1 else f"s{lo-1}"
        instrs = ", ".join(f"op{i}" for i in range(lo, hi+1))
        lines += [f"theorem block{lo} : Cert.Covers d {left} [{instrs}] s{hi} :=",
                  "  " + join([f"check{i}" for i in range(lo, hi+1)]), ""]
        blocks.append(f"block{lo}")
    lines += [f"theorem certified : Cert.Covers d Cert.start d.code s{n} :=",
              "  " + join(blocks), "", "#print axioms certified",
              f"end StarkGen.FiatShamir.Discharge.Fixtures.{ns}", ""]
    body = "\n".join(lines)
    assert not re.search(r"\b(rfl|simp|norm_num|decide|native_decide)\b", body)
    emit(mod, body)


seen = []
for row in args.log.read_text().splitlines():
    if not row.startswith("air "):
        continue
    _, k, v = row.split(" ", 2)
    v = v.replace("StarkGen.Bytecode.", "")
    if k == "fixture":
        fields, ops, hints = {}, [], []
        name = v
    elif k == "op":
        ops.append(v.replace("Instr.", "."))
    elif k == "hint":
        hints.append(v)
    elif k == "counts":
        assert int(v.split()[0]) == sizes[name]
        walk(name, fields, ops, hints)
        seen.append(name)
    else:
        fields[k] = v
assert seen == list(sizes)
