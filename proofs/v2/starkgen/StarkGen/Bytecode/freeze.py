"""Check the two Rust vectors and emit the Lean fragments and certificates."""
import argparse
import hashlib
import re
import struct
from pathlib import Path

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
ids = ['1c386467c2b5096496652074dffb083c70db93e5f9b1784d5a6c9cb599bb5e64',
       'b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08']
ns = 'StarkGen.Bytecode.Payment.Frozen'


def write(module, imports, lines):
    path = base / (module + '.lean')
    head = [f'import StarkGen.Bytecode.{i}' for i in imports]
    text = '\n'.join(head + ['', '-- From the two Rust vectors by freeze.py.',
        f'namespace {ns}', 'open Wire', 'set_option maxRecDepth 8192',
        'set_option maxHeartbeats 1200000', ''] + lines + [f'end {ns}', ''])
    assert not re.search(r'\b(simp|rfl|norm_num|decide|native_decide)\b', text)
    if args.check:
        if text != path.read_text():
            raise SystemExit(f'stale {path.name}')
    else:
        path.write_text(text)


def lit(bs):
    return '[' + ','.join(map(str, bs)) + ']'


def tree(xs, op):
    if len(xs) == 1:
        return xs[0]
    k = (len(xs)+1)//2
    return op(tree(xs[:k], op), tree(xs[k:], op))


def concat(xs):
    return tree(xs, lambda a,b: f'({a} ++ {b})')


def join(xs):
    return 'by have h := ' + tree(xs, lambda a,b: f'(Wire.join {a} {b})') + '; exact h'


def read(v):
    data = (base / 'vectors' / f'payment.v{v}').read_bytes()
    assert hashlib.sha256(data).hexdigest() == ids[v-1]
    assert data[:8] == b'ASPISAIR'
    assert struct.unpack_from('<HHI', data, 8) == (v, 6*(v-1), len(data))
    sections, i = [data[:48]], 48
    for n in struct.unpack_from('<8I', data, 16):
        sections.append(data[i:i+n])
        i += n
    assert i == len(data)
    return sections


def program(raw):
    lengths = [0,7,7,7,5,9,9,9,5,11,15,4,4,0,0,0,6,8,5,5,7,7,0,0,7,9,0,0,3,3,0,0,5,7,8,6,16,13,4]
    records = []
    pos = 4
    while pos < len(raw):
        op = raw[pos]
        n = lengths[op]
        assert n
        if op in (11,12,35,38):
            n += {11:2,12:6,35:9,38:9}[op] * raw[pos+3]
        elif op == 37:
            n += 6*raw[pos+4]
        records.append(raw[pos:pos+n])
        pos += n
    assert pos == len(raw)
    assert struct.unpack_from('<HH',raw) == (452,len(records))
    return records


a,b = read(1), read(2)
assert a[1:7] == b[1:7] and a[7][:72] == b[7][:72]
common = [f'def sec{i} : Bytes := {lit(a[i])}' for i in range(1,7)]
common += [f'def tbStart : Bytes := {lit(a[7][:72])}']
for v, sections in enumerate([a,b],1):
    common += [f'-- SHA-256 {ids[v-1]}',
               f'def directory{v} : Bytes := {lit(sections[0])}',
               f'def start{v} : Bytes := {lit(sections[8][:4])}']
write('FrozenHeader', ['PaymentV2','Wire'], common)

# Each compiled instruction consumes just its own bytes for an arbitrary suffix.
for v, sections in enumerate([a,b],1):
    records = program(sections[8])
    assert len(records) == 296-v
    d = 'payment_description' if v == 1 else 'paymentV2'
    lines, chunks, proofs = [], [], []
    for k in range(0,len(records),8):
        part = records[k:k+8]
        name = f'code{v}_{k}'
        chunks.append(name)
        proofs.append('read'+name)
        ops = ','.join(f'W{v}.op{i+1}' for i in range(k,k+len(part)))
        lines += [f'def {name} : Bytes := {lit(b"".join(part))}',
                  f'theorem read{name} : Sequence instr {name} [{ops}] :=',
                  '  ⟨fun rest => Eq.refl (some (_,rest))⟩']
    lines += [f'def program{v} := {concat(chunks)}',
              f'theorem readProgram{v} : Sequence instr program{v} {d}.code :=',
              '  '+join(proofs), f'#print axioms readProgram{v}']
    write(f'FrozenCode{v}', ['FrozenHeader',f'WalkV{v}_tail'],lines)

# The table order is (side, lo, block). Runs use a different primary key.
entries = list(struct.iter_unpack('<BHBIBBH',a[7][72:]))
assert len(entries) == 278
entry = lambda e: '⟨'+','.join(map(str,e))+'⟩'
key = lambda e: (e[0],e[2],e[4],e[5],e[6],e[1])
lines, chunks, proofs = [], [], []
for i in range(18):
    name = f'raw{i}'
    chunks.append(name)
    proofs.append('read'+name)
    lines += [f'def {name} : Bytes := {lit(a[7][72+192*i:72+192*(i+1)])}',
              f'theorem read{name} : Sequence entry {name} entries{i} :=',
              '  ⟨fun rest => Eq.refl (some (_,rest))⟩']
lines += [f'def table1 := {concat(chunks)}', 'theorem readEntries : Sequence entry table1 table.entries :=',
          '  '+join(proofs), '#print axioms readEntries']
write('FrozenEntries',['FrozenHeader'],lines)

lines = []
def sort_tree(es, i='R'):
    if len(es) == 1:
        src, proof = lit(map(entry,es)), f'leaf {entry(es[0])}'
    else:
        k = (len(es)+1)//2
        left = sort_tree(es[:k],i+'L')
        right = sort_tree(es[k:],i+'R')
        src = f'(src{left} ++ src{right})'
        proof = f'sortNode proof{left} proof{right} (Eq.refl true) (Eq.refl dst{i})'
    lines.extend([f'def src{i} : List Entry := {src}',
                  f'def dst{i} : List Entry := {lit(map(entry,sorted(es,key=key)))}',
                  f'theorem proof{i} : SortedAs src{i} dst{i} := {proof}'])
    return i


sort_tree(entries)
lines += ['theorem sortedEntries : SortedAs table.entries dstR := proofR', '#print axioms sortedEntries']
write('FrozenSort',['SortCertificate','Wire'],lines)
rs = b[7][74:]
runs,expanded = [],[]
while rs:
    *fields,n = struct.unpack_from('<BBBBHH',rs)
    size = 8+6*n
    items = list(struct.iter_unpack('<HI',rs[8:size]))
    side,lo,win,cond,cp = fields
    es = [(side,block,lo,tag,win,cond,cp) for block,tag in items]
    expanded.extend(es)
    runs.append((rs[:size],es,'⟨'+entry(fields)+','+lit(items)+'⟩'))
    rs = rs[size:]
assert expanded == sorted(entries,key=key) and len(runs) == 136
lines, proofs, chunks = [], [], []
for k in reversed(range(0,len(runs),8)):
    raw,es,values = zip(*runs[k:k+8])
    lines += [f'def rr{k} : Bytes := {lit(b"".join(raw))}',
              f'def es{k} : List Entry := {lit(entry(e) for group in es for e in group)}',
              f'def rs{k} : List CopyRun := {lit(values)}',
              f'theorem parse{k} : Sequence runRecord rr{k} rs{k} := ⟨fun rest => Eq.refl (some (_,rest))⟩']
    proofs.insert(0,f'parse{k}')
    chunks.insert(0,f'rr{k}')
    if k == 128:
        lines += [f'theorem group{k} : Grouped es{k} rs{k} := Eq.refl _']
        src,out = f'es{k}',f'rs{k}'
    else:
        src,out = f'(es{k} ++ {src})',f'(rs{k} ++ {out})'
        lines += [f'theorem group{k} : Grouped {src} {out} := prepend group{k+8} (Eq.refl _)']
lines += [f'def runs := {out}', f'def stream := {concat(chunks)}',
          'theorem compiled : compileRuns table = runs := schedule sortedEntries group0',
          'theorem readRuns : Sequence runRecord stream runs := '+join(proofs),
          f'def runCount : Bytes := {lit(b[7][72:74])}', 'def table2 := runCount ++ stream',
          '#print axioms compiled', '#print axioms readRuns']
write('FrozenRuns',['FrozenSort','FrozenHeader'],lines)

# Split by tag until both endpoints of each key lie in a small leaf.
lines = []
def split_pairs(es, lo, hi):
    name = f'part{lo}_{hi}'
    lines.append(f'def {name} : List Entry := {lit(map(entry,es))}')
    if hi-lo <= 5:
        body = '⟨Eq.refl true⟩'
    else:
        m = (lo+hi)//2
        left = split_pairs([e for e in es if e[3]<m],lo,m)
        right = split_pairs([e for e in es if e[3]>=m],m,hi)
        body = f'tagSplit {name} {m} (Eq.refl {left}) (Eq.refl {right}) ok{left} ok{right}'
    lines.append(f'theorem ok{name} : Pairs {name} := {body}')
    return name


split_pairs(entries,0,139)
lines += ['theorem allPairs : Pairs table.entries := okpart0_139', '#print axioms allPairs']
write('FrozenPairs',['Partition','Wire'],lines)

lines = []
for k in range(18):
    lines += [f'theorem small{k} : chunkOk entries{k} {16*k} := ⟨Eq.refl true,Eq.refl true⟩']
lines += ['theorem table_ok : tableOk payment_description table = true ∧ pairsOk table = true := by',
          '  apply tableChecks']
for side in [1,2]:
    expr = f'small0.{side}'
    for k in range(1,18):
        expr = f'(appendAll {expr} small{k}.{side})'
    lines += ['  · have h := '+expr, '    exact h']
lines += ['#print axioms table_ok']
write('FrozenTable',['PaymentTable'],lines)
