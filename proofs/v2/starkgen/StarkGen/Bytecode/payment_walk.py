"""Generate checked steps from the output of PaymentHints.lean."""
from pathlib import Path
import argparse
import ast
import re

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("log", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
s = (here / "PaymentData.lean").read_text()
blocks = re.findall(r"def (\w+) : List Instr :=\s+\[(.*?)\]\n\n", s, re.S)
hints = iter(row.split(" ", 3)[1:] for row in args.log.read_text().splitlines()
             if row.startswith("hint "))


def write(name, lines):
    path = here / (name + ".lean")
    body = "\n".join(lines) + "\n"
    assert not re.search(r"\b(rfl|decide|simp|norm_num|native_decide)\b", body)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"stale {name}")
    else:
        path.write_text(body)


def chain(names):
    while len(names) > 1:
        names = [f"(Cert.join {names[k]} {names[k+1]})" if k+1 < len(names)
                 else names[k] for k in range(0, len(names), 2)]
    return names[0]


def left(names):
    acc = names[0]
    for item in names[1:]:
        acc = f"(Cert.join {acc} {item})"
    return acc


for version, d in [(1, "payment_description"), (2, "paymentV2")]:
    n = 0
    prev = "Cert.start"
    chunks = []
    imp = "PaymentV2"
    for b, (block, code) in enumerate(blocks):
        name = f"WalkV{version}_{block}"
        ns = f"StarkGen.Bytecode.Payment.W{version}"
        lines = [f"import StarkGen.Bytecode.{imp}", "import StarkGen.Bytecode.WalkCertificate",
                 "", "-- Checked by payment_walk.py against the hints and PaymentData.",
                 f"namespace {ns}", "set_option maxRecDepth 8192",
                 "set_option maxHeartbeats 1500000", ""]
        if block == "lookup":
            lines.insert(1, "import StarkGen.Bytecode.Restore")
            lines.insert(1, "import StarkGen.Bytecode.Upgrade")
            pk = "packed" if version == 1 else "packedV2"
            lines += [f"theorem middleWalk : Cert.Covers {d} s10 {pk} {prev} :=",
                      ("  by rw [packedV2, packed, " + ", ".join(["upgrade_append"]*15) + "]; exact "
                       if version == 2 else "  ") + left(chunks[2:]),
                      f"def saved := Cert.restore s10 {prev}",
                      f"theorem middleSaved : Cert.Covers {d} s10 {pk} saved :=",
                      "  Cert.restored middleWalk (Eq.refl true)", ""]
            chunks = chunks[:2] + ["middleSaved"]
            prev = "saved"
        steps = []
        base = prev
        upgraded = version == 2 and block.startswith("packed")
        for i in re.split(r",\n  (?=\.)", code):
            if upgraded and i.startswith(".sel 173 "):
                continue
            n += 1
            r, clean, values = next(hints)
            ds = ast.literal_eval(values)
            assert all(len(row) == 10 for row in ds)
            if i.startswith(".emit"):
                assert not ds
            else:
                assert int(r) == int(i.split()[1]) and ds, (n, i, r)
            if len(ds) > 1 and ds.count(ds[0]) == len(ds):
                values = f"(List.replicate {len(ds)} {ds[0]})"
            instr = "promote (" + i + ")" if upgraded else i
            # POS2 has six ordinary outputs and one auxiliary output.
            # LOGUP and the selector sum read entire selector blocks.
            if i.startswith((".pos2", ".logup", ".selsum", ".dots")):
                lines.append(f"-- {i.split()[0][1:]} block")
            lines += [f"def op{n} : Instr := {instr}",
                      f"def hint{n} : Cert.Hint := ⟨{r}, {values}, {clean}⟩",
                      f"def s{n} := Cert.save (Cert.next {d} {prev} op{n}) hint{n}",
                      f"theorem check{n} : Cert.Covers {d} {prev} [op{n}] s{n} :=",
                      f"  Cert.certify {d} {prev} op{n} hint{n} (Eq.refl true)", ""]
            steps.append(f"check{n}")
            prev = f"s{n}"
        chunk = "(upgrade " + block + ")" if upgraded else block
        chunks.append(f"block{b}")
        lines += [f"theorem block{b} : Cert.Covers {d} {base} {chunk} {prev} :=",
                  "  " + chain(steps)]
        if block == "tail":
            assert n == 296 - version
            lines += ["", f"theorem certified : Cert.Covers {d} Cert.start {d}.code {prev} :=",
                      "  " + left(chunks), "", "#print axioms certified"]
        lines += [f"end {ns}"]
        write(name, lines)
        imp = name
assert next(hints, None) is None
