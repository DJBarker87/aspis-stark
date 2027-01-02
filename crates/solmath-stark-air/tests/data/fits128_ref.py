"""Integer registration price and reproducible differential vectors. See FITS128-SPEC.md."""
import argparse
import gzip
import hashlib
import io
from math import isqrt
from pathlib import Path
import re
from struct import pack_into, unpack_from
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
FIX = HERE / "fixtures"
VECTORS = HERE.parents[1] / "Bytecode/vectors"
TABLE = HERE / "fits128-vectors.tsv"
ARCHIVE = FIX / "payment-mutations.tar.gz"
P, D = 2**31 - 1, 2**256
A = (D + P**5 - 1) // P**5
E = D - P*A


def checked(x, bits=128):
    if x < 0 or x.bit_length() > bits:
        raise OverflowError(bits)
    return x


def big(x):
    return checked(x, 3072)


def fields(data):
    n, base, c2, c1, opens = unpack_from("<BHHHB", data, 48)
    pr = 48 + unpack_from("<I", data, 16)[0]
    b, q, blocks, draws, k, attempts, degree = unpack_from("<BBBHBBB", data, pr)
    slots = unpack_from("<HHH", data, pr+17)
    counts = unpack_from("<HHHB", data, pr+34)
    return (n, base, c2, c1, opens, b, q, blocks, draws, k, attempts,
            degree, data[pr+10], *counts, *slots)


def price(params, *, raw=False, widths=None):
    """After structural checks, derive, wf and side. Return the old and new comparisons."""
    (n, base, c2, c1, opens, b, q, blocks, _, k, attempts, degree,
     zk, lanes, helpers, links, link_degree, u, v, w) = params
    if not raw and not (8 <= n <= 20 and 1 <= b <= 28-n and 1 <= q <= 64 and 1 <= k <= 4):
        raise ValueError("geometry outside the AIR format")
    cols = base + c2 + c1
    R, N, s, f = 1 << n, 1 << (n+b), n+b-2, n-4
    t = 1 + isqrt((121*R*N-1)//100)
    m = 4*((t+15)//16)-1
    l = checked(N*max(t-R, 0)) // checked(t*t-N*R)

    def ceil(x, y):
        return (checked(x)+y-1)//y

    k0 = ceil(1331*N*N, 3*R)
    k1, k2 = (ceil(1331*(N//i)**2, R//i-1) for i in (4, 16))
    transcript = checked(9*n + 2*cols + k*attempts + 2*blocks + 31)
    merkle = checked(u+v+w+3*q+3*max(q-1, 0))
    V = checked(transcript + merkle)
    j = checked(checked(V*(V-1))//2 + V*(V+1))
    inner = max(lanes-1, 0)+n+helpers+1+n*degree+opens+zk+k
    sa = checked(l*inner+2*max(q-1, 0)+1+2*f)
    copy_degree = checked(links*(link_degree+4))
    copy = checked(l*copy_degree**2)
    sb = checked(copy+max(cols-1, 0)*k0+2*l+k1+6*l+k2+6*l)
    da = checked((n-1)*n*(1+degree)*l + (f-1)*2*f)
    db = checked(V*copy)
    sq = checked(s*q)
    if sq > 4096:
        raise OverflowError("sq")
    M = max(512, sq)
    W = big(E**k << M)
    pairs = checked(l*max(l-1, 0)//2)
    ood = big(pairs * (R*A)**k << M)
    query = big(m**q * (W >> sq))

    def numerator(x, y):
        return big(big(checked(x)*A*(W >> 256)) + big(checked(y)*A*A*(W >> 512))
                   + ood + query)

    old = numerator(sa, sb)
    U = numerator(sa+da, sb+db)
    lhs = big(big((2**92 + 1)*U) + big(j*(W >> 164)))
    if widths is not None:
        extra = dict(t2=(t+15)//16, t1=m+1, ln=N*(t-R), ld=t*t-N*R,
                     c0=(cols-1)*k0+2*l, c1term=k1+6*l, c2term=k2+6*l,
                     SA=sa+da, SB=sb+db, mp=m**q, ua=(sa+da)*A*(W >> 256),
                     ub=(sb+db)*A*A*(W >> 512), first=(2**92+1)*U, second=j*(W >> 164))
        for key, val in {**locals(), **extra}.items():
            if type(val) is int:
                widths[key] = max(widths.get(key, 0), val.bit_length())
    return old, W >> 128, lhs, W >> 36, V, U, W, j


def raw_test(p):
    _, _, lhs, rhs, v, u, w, j = price(p, raw=True)
    return (v, u, w, j, int(lhs <= rhs))


def fits128(data):
    """Numeric decision on a validated description. Invalid geometry or overflow rejects."""
    try:
        _, _, lhs, rhs, *_ = price(fields(data))
        return lhs <= rhs
    except (ValueError, OverflowError):
        return False


def mutations():
    # register_diff.rs uses one continuous xorshift64 stream, including repeated cases.
    state = 0x517cc1b727220a95
    mask = (1 << 64)-1

    def draw():
        nonlocal state
        state ^= (state << 13) & mask
        state ^= state >> 7
        state ^= (state << 17) & mask
        return state

    for version in ("payment.v1", "payment.v2"):
        seed = (VECTORS/version).read_bytes()
        for i in range(4000):
            data = bytearray(seed)
            pos = draw() % len(seed)
            data[pos] ^= (draw() & 255) | 1
            yield f"{version}/{i:04}.bin", bytes(data)


def boundary():
    seed = (FIX/"small").read_bytes()
    pr = 48 + unpack_from("<I", seed, 16)[0]
    for i in range(24):
        for degree in (52, 53):
            d = bytearray(seed)
            d[pr+5] = 2+i%3
            d[pr+6] = 1+11*i
            d[pr+7] = degree
            pack_into("<H", d, pr+21, 65535-i)
            assert fits128(d) == (degree == 52)
            yield f"degree-{i:02}-{degree}", bytes(d)
    # Largest wire operands and the first out-of-range geometry values.
    for name, offset, values in [
        ("blowup", 0, [0, 1, 19, 20, 21]), ("q", 1, [0, 1, 63, 64, 65]),
        ("blocks", 2, [0, 7, 8, 254, 255]), ("ood", 5, [0, 1, 3, 4, 5]),
        ("attempts", 6, [0, 1, 254, 255]), ("degree", 7, [1, 2, 254, 255]),
        ("link-degree", 40, [63, 64, 65, 255]),
    ]:
        for value in values:
            d = bytearray(seed)
            d[pr+offset] = value
            yield f"wire-{name}-{value}", bytes(d)
    for name, offset in [("slot", 21), ("lanes", 34), ("helpers", 36), ("links", 38)]:
        for value in [0, 1, 65534, 65535]:
            d = bytearray(seed)
            pack_into("<H", d, pr+offset, value)
            yield f"wire-{name}-{value}", bytes(d)
    for k in range(1, 5):
        d = bytearray((FIX/"maximum").read_bytes())
        d[pr+1], d[pr+5] = 64, k
        yield f"wide-{k}", bytes(d)


def cases():
    for name in ("fibonacci", "chain", "payment.v1", "payment.v2", "preimage",
                 "range_check", "claim", "allowlist", "small", "maximum"):
        path = (VECTORS if name.startswith("payment") else FIX)/name
        yield name, path.read_bytes(), ""
    for stem in ("agreement", "active", "s12_domains"):
        path = (VECTORS if stem != "s12_domains" else FIX)/(stem+".tsv")
        for i, line in enumerate(path.read_text().splitlines()):
            value = next(col for col in line.split("\t") if len(col) >= 8
                         and len(col) % 2 == 0 and re.fullmatch("[0-9a-fA-F]+", col))
            yield f"corpus/{stem}/{i}", bytes.fromhex(value), ""
    for name in ("payment.v1", "payment.v2"):
        yield f"corpus/{name}", (VECTORS/name).read_bytes(), ""
    for name, data in mutations():
        yield "corpus/"+name, data, "fixtures/"+ARCHIVE.name+"!"+name
    for name, data in boundary():
        yield "boundary/"+name, data, ""


def rust_verdicts(exe, rows):
    # The unmodified CLI accepts unique inputs only. Read its per-index
    # decisions, then require exit zero on the reconstructed expectation file.
    unique = list(dict.fromkeys(data for _, data, _ in rows))
    with tempfile.TemporaryDirectory() as tmp:
        table, empty = Path(tmp)/"input", Path(tmp)/"empty"
        empty.touch()

        def run(positive):
            with table.open("w") as f:
                for i, data in enumerate(unique):
                    print(i, str(i in positive).lower(), data.hex(), sep="\t", file=f)
            return subprocess.run([exe, table, empty], capture_output=True, text=True)

        probe = run(set())
        indices = {int(x) for x in re.findall(r"DISAGREEMENT agreement.tsv case (\d+): lean=false rust=Ok", probe.stderr)}
        assert probe.returncode == 1 and indices, probe.stderr[:500]
        final = run(indices)
        assert final.returncode == 0, final.stderr[:500]
        print(final.stdout.splitlines()[0])
        return {data: i in indices for i, data in enumerate(unique)}


def write_archive():
    with ARCHIVE.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w|") as out:
            for name, data in mutations():
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                out.addfile(entry, io.BytesIO(data))


def read_archive():
    with tarfile.open(ARCHIVE, "r|gz") as tar:
        for entry in tar:
            yield entry.name, tar.extractfile(entry).read()


def width_table():
    widths = {}
    for n in range(8, 21, 2):
        for b in range(1, 29-n):
            for q in range(1, 65):
                for k in range(1, 5):
                    price((n, 252, 2, 1, 4, b, q, 255, 2040, k, 255, 255, 1,
                           1024, 4, min(2048, 4 << n), 64, 65535, 65535, 65535),
                          widths=widths)
    print(dict(sorted(widths.items())))


def guard_tests():
    # Arithmetic unit tests beyond the wire range. Last fit and first overflow.
    for bits in (128, 3072):
        limit = 1 << bits
        for op, last in [(lambda x: x+1, limit-2), (lambda x: x*3, (limit-1)//3),
                         (lambda x: x << 7, (limit >> 7)-1),
                         (lambda x: x*x, isqrt(limit-1))]:
            checked(op(last), bits)
            try:
                checked(op(last+1), bits)
            except OverflowError:
                continue
            raise AssertionError((bits, last))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="regenerate with pinned lean_agreement executable")
    parser.add_argument("--expand", type=Path, help="write all-hex TSV")
    parser.add_argument("--lean", type=Path, help="write arithmetic projections for FitsVectors.lean")
    parser.add_argument("--widths", action="store_true", help="enumerate maximum intermediate widths")
    args = parser.parse_args()
    if args.widths:
        width_table()
    guard_tests()
    rows = list(cases())
    assert len(rows) == 14740
    if args.native:
        old = rust_verdicts(args.native.resolve(), rows)
        write_archive()
    else:
        previous = iter(TABLE.read_text().splitlines())
        assert next(previous) == "case\tsha256\tdescription\told\tnew"
        archive = read_archive()
    header = "case\tsha256\tdescription\told\tnew\n"
    result = [header]
    expanded = [header]
    lean = []
    stats = {}
    for i, (label, data, path) in enumerate(rows):
        if args.native:
            was = old[data]
        else:
            recorded = next(previous)
            was = recorded.split("\t")[3] == "true"
            if path:
                assert next(archive) == (path.split("!")[1], data)
        now = was and fits128(data)
        if was:
            a, b, *_ = price(fields(data))
            assert a <= b
        if i < 10:
            assert was and now == (i < 8)
        if label.startswith("boundary/degree-"):
            assert was and now == label.endswith("-52")
        sha = hashlib.sha256(data).hexdigest()
        start = f"{label}\t{sha}\t"
        end = f"\t{str(was).lower()}\t{str(now).lower()}"
        line = start + (path or data.hex()) + end
        if not args.native:
            assert line == recorded, label
        result.append(line+"\n")
        if args.expand:
            expanded.append(start+data.hex()+end+"\n")
        group = label.split("/")[0] if "/" in label else "fixtures"
        key = (group, was, now)
        stats[key] = stats.get(key, 0)+1
        if group != "corpus" or i % 67 == 0 or "s12_domains" in label:
            p = fields(data)
            # Invalid wire geometry has no registration price. Compare the raw
            # natural-number test on all projections, even those rejected earlier.
            n, b, q, k = p[0], p[5], p[6], p[9]
            if group == "corpus" and not (8 <= n <= 20 and 1 <= b <= 28-n and
                                          1 <= q <= 64 and 1 <= k <= 4):
                continue
            lean.append(" ".join(map(str, (*p, *raw_test(p))))+"\n")
    if args.native:
        TABLE.write_text("".join(result))
    else:
        assert next(previous, None) is None and next(archive, None) is None
    if args.expand:
        args.expand.write_text("".join(expanded))
    if args.lean:
        args.lean.write_text("".join(lean))
    print(stats, "Lean projections", len(lean))


if __name__ == "__main__":
    main()
