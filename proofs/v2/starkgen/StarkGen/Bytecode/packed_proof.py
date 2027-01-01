"""Emit the small register-preservation proofs against the hand equations.

Run in this directory with --check to verify the proof files. The only
inputs are the instruction operands in PaymentData.lean. The arithmetic
formulas and register correspondence are independent Lean definitions.
"""
from pathlib import Path
import argparse
import re

parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
check = parser.parse_args().check


def write(path, source):
    if check:
        if path.read_text() != source:
            raise SystemExit(f"Stale proof file: {path}")
    else:
        path.write_text(source)


intro = """noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)
"""
data = Path('PaymentData.lean').read_text()

def sources(op, dest, rest, body):
    if op in ('linc', 'sum'):
        start = body.index(f'.{op} {dest} ')
        terms = body[start:].split(']')[0].split('[', 1)[1]
        pattern = r'\((\d+),' if op == 'linc' else r'\d+'
        return re.findall(pattern, terms)
    indices = re.findall(r'\d+', rest)
    return indices[1:] if op in ('sel', 'ldpub') else indices


last = 167
for c in range(16):
    body = data.split(f'def packed{c} : List Instr :=')[1].split('\ndef ')[0]
    ops = re.findall(r'^  \[?\.(\w+) (\d+)(.*)', body, re.M)
    first = last
    proof = [f'  unfold packed{c}']
    for op, dest, rest in ops:
        if int(dest) != last:
            raise ValueError(f'Expected register {last} at {op} {dest}')
        last += 11 if op == 'dots' else 1
        proof += [f'  apply single (b := {last})', '  · intro s hs']
        if op == 'dots':
            proof += [
                '    apply dot_eq s _ _ hs (by decide)',
                '    intro j hj',
                '    interval_cases j <;> rfl',
            ]
            continue
        proof += ['    simp only [step]', '    apply grow hs']
        if op in ('linc', 'sum'):
            proof.append('    simp only [List.map_cons,List.map_nil]')
        reads = list(dict.fromkeys(sources(op, dest, rest, body)))
        if reads:
            terms = [f'hs {r} (by decide)' for r in reads]
            rows = [', '.join(terms[i:i+4]) for i in range(0, len(terms), 4)]
            proof.append('    rw [' + ',\n        '.join(rows) + ']')
        proof.append('    rfl')
    proof += ['  exact fun _ h => h', '']
    if c % 4 == 0:
        out = ['import StarkGen.Bytecode.PackedProof\n', intro]
    out.append(f'theorem block{c} : Segment e {first} {last} packed{c} := by')
    out += proof
    if c % 4 == 3:
        out.append('end StarkGen.Bytecode.Payment.Hand\n')
        write(Path(f'PackedBlock{c//4}.lean'), '\n'.join(out))

joins = '(block0 e)'
for i in range(1, 16):
    joins = f'(join {joins} (block{i} e))'
out = [*(f'import StarkGen.Bytecode.PackedBlock{i}' for i in range(4)), intro,
"""theorem arithmetic_eq : packedLanes e = arithmetic e := by
  have cert : Segment e 167 439 packed := by
    unfold packed
    exact """ + joins + """
  have hs : Agree e (start e) 167 := by
    intro j hj
    simp only [wire,ite_eq_left hj]
  have hm : Agree e (middle e) 439 := cert _ hs
  have hb : destinations.all (fun j => decide (j < 439)) = true := rfl
  refine (List.map_congr_left (l := destinations)
    (fun j hj => hm j (of_decide_eq_true (List.all_eq_true.mp hb _ hj)))).trans ?_
  rfl

#print axioms arithmetic_eq
end StarkGen.Bytecode.Payment.Hand
"""]
write(Path('PackedEquality.lean'), '\n'.join(out))
