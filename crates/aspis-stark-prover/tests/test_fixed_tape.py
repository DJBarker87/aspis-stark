"""Exact joint laws of a four-cell sumcheck and opening over F3 and F3[i]."""
from collections import Counter
from itertools import product
import unittest

F = range(3)
COLUMNS = tuple(product(F, repeat=4))
ZERO = (0,) * 4


def mle(c, x, y):
    return ((1-x)*((1-y)*c[0]+y*c[1]) + x*((1-y)*c[2]+y*c[3])) % 3


def observe(c, a):
    # alpha = (a,1). D = (common constant, spare, X slope, Y slope).
    return bytes((mle(c, a, 1), (c[0]+a*c[2]+c[3]) % 3))


def rounds(c, d, a):
    # Public claim c[0]+c[1] = 0. The correction cancels the padding
    # sum on the cube and vanishes at the ordinary opening.
    def summand(x, y):
        correction = (y-1)*2*(c[2]+c[3])
        return (mle(c, x, y)+correction+d[0]+x*d[2]+y*d[3]) % 3

    total = sum(d[0]+x*d[2]+y*d[3] for x, y in product(range(2), repeat=2)) % 3
    first = sum(summand(0, y) for y in range(2)) % 3
    second = summand(a, 0)
    claim = (first+a*(total-2*first)) % 3
    assert claim == (second+summand(a, 1)) % 3
    assert (claim-second) % 3 == (observe(c, a)[0]+observe(d, a)[1]) % 3
    return bytes((total, first, second))


def fold(q, a):
    # One four-way fold, weight = ordinary + mask, 1/4 = 1 in F3.
    w = (1, 1-a, a, a+1)
    poly = [0]*7
    for j, k in product(range(4), repeat=2):
        poly[j+(-k % 4)] += q[j]*w[k]
    assert (poly[0]+poly[4]) % 3 == sum(observe(q, a)) % 3
    final = sum(v*2**j for j, v in enumerate(q))
    return bytes(v % 3 for v in poly[:4]+poly[5:]+[final])


def law(witness, a=2, omit=None):
    # Compute the two F3 components separately since the fold point is 2.
    # Q = A + D + (1+i)U + (1-i)V, i^2 = -1. Cache only deterministic maps.
    sums = {(x, y): tuple((u+v) % 3 for u, v in zip(x, y))
            for x, y in product(COLUMNS, repeat=2)}
    folds = {c: fold(c, a) for c in COLUMNS}
    uv = []
    for u, v in product([ZERO] if omit == 'U' else COLUMNS,
                        [ZERO] if omit == 'V' else COLUMNS):
        imag = tuple((x-y) % 3 for x, y in zip(u, v))
        uv.append((sums[u, v], observe(u, a)+observe(v, a)+folds[imag]))

    counts = Counter()
    pads = [(0, 0)] if omit == 'padding' else product(F, repeat=2)
    for p, t in pads:
        c = (witness, -witness % 3, p, t)
        for d in COLUMNS:
            prefix = rounds(c, d, a)+observe(c, a)+observe(d, a)
            real = sums[c, d]
            counts.update(prefix+suffix+folds[sums[real, shift]] for shift, suffix in uv)
    return counts


class FixedTape(unittest.TestCase):
    def test_joint(self):
        for a, omit in [(2, None), (2, 'padding'), (2, 'U'), (2, 'V'), (0, None)]:
            with self.subTest(a=a, omit=omit):
                # Image cardinalities give the ranks on the two free cells and D spare.
                self.assertEqual(len({observe((0, 0, p, t), a)
                                      for p, t in product(F, repeat=2)}), 9 if a else 3)
                self.assertEqual(len({observe((0, p, 0, 0), a)[0] for p in F}), 3)
                left, right = law(0, a, omit), law(1, a, omit)
                size = 3**(14 - {None: 0, 'padding': 2, 'U': 4, 'V': 4}[omit])
                self.assertEqual(sum(left.values()), size)
                self.assertEqual(sum(right.values()), size)
                self.assertEqual(left == right, a == 2 and omit is None)
                del left, right


# Eight cells, degree two. Compute squared histogram distances by counting
# equal-output pairs. Every difference of independent draws occurs equally
# often. All messages below are linear in the columns on this external tape.
CUBE = tuple(product(range(2), repeat=3))
VECTORS = tuple(product(F, repeat=8))
Z8 = (0,)*8


def weights(x):
    a, b, c = x
    return tuple((a if i else 1-a)*(b if j else 1-b)*(c if k else 1-c) % 3
                 for i, j, k in CUBE)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v)) % 3


def powers(x):
    return (1, 0) + tuple(z**j % 3 for z in x for j in (1, 2))


def gated_rounds(active, alpha, c, d):
    # D[1] is spare, D[0] combines the three constant terms.
    def term(x):
        w = weights(x)
        gate = sum(w[i] for i in active)
        return (gate*dot(w, c) + dot(powers(x), d)) % 3

    claim = sum(dot(powers(x), d) for x in CUBE) % 3
    transcript = [claim]
    for i, a in enumerate(alpha):
        y = [sum(term(alpha[:i]+(z,)+s) for s in product(range(2), repeat=2-i)) % 3
             for z in F]
        assert claim == (y[0]+y[1]) % 3
        # Interpolate f(0), f(1), f(2) and omit the linear coefficient.
        transcript.extend((y[0], -sum(y) % 3))
        claim = y[a]
    assert claim == term(alpha)
    return tuple(transcript)


def folded(q, w):
    # The same four-way fold as fold(), now with two output entries.
    poly = [0]*7
    for off in (0, 4):
        for j, k in product(range(4), repeat=2):
            poly[j+(-k % 4)] += q[off+j]*w[off+k]
    assert (poly[0]+poly[4]) % 3 == dot(q, w)
    finals = [sum(q[off+j]*2**j for j in range(4)) for off in (0, 4)]
    return tuple(v % 3 for v in poly[:4]+poly[5:]+finals)


def distance_counts(active, alpha):
    # A, D, U and V must each have zero difference in both direct
    # observations. Real and imaginary fold differences must vanish too.
    w, m = weights(alpha), powers(alpha)
    fw = tuple(a+b for a, b in zip(w, m))
    kernel = [v for v in VECTORS if dot(v, w) == dot(v, m) == 0]
    d_hist = Counter((gated_rounds(active, alpha, Z8, d), folded(d, fw)) for d in kernel)
    uv = Counter(folded(v, fw) for v in kernel)
    zero = (0,)*8
    # Imaginary difference zero forces fold(U) = fold(V). The real
    # contribution is then twice that common value.
    both = Counter({tuple(2*a % 3 for a in f): n*n for f, n in uv.items()})
    one = Counter({zero: uv[zero]})
    free = [j for j in range(8) if j not in active]
    assert len(free) == 5
    images = set()
    spare = {dot(w, (0, s)+(0,)*6) for s in F}
    assert len(spare) == 3
    counts = Counter()
    for witness, pads in product((0, 1), product(F, repeat=5)):
        c = [witness, -witness]+[0]*6
        for j, v in zip(free, pads):
            c[j] = v
        obs = dot(w, c), dot(m, c)
        if witness == 0:
            images.add(obs)
        if obs != (0, 0):
            continue
        r = tuple(-x % 3 for x in gated_rounds(active, alpha, c, Z8))
        fc = folded(c, fw)
        for (rd, fd), n in d_hist.items():
            if r != rd:
                continue
            need = tuple((-x-y) % 3 for x, y in zip(fc, fd))
            counts[witness, None] += n*both[need]
            if not any(pads):
                counts[witness, 'padding'] += n*both[need]
            for omit in ('U', 'V'):
                counts[witness, omit] += n*one[need]
    return len(images), counts


class SparseFixedTape(unittest.TestCase):
    def test_joint(self):
        for active in [(0, 1, 2), (0, 1, 3)]:
            for alpha in [(2, 2, 2), (0, 0, 1)]:
                image, counts = distance_counts(active, alpha)
                self.assertEqual(image, 9 if alpha[0] else 3)
                for omit in (None, 'padding', 'U', 'V'):
                    draws = 3**(29 - {None: 0, 'padding': 5, 'U': 8, 'V': 8}[omit])
                    within, cross = counts[0, omit], counts[1, omit]
                    self.assertGreater(within, 0)
                    squared_distance = 2*draws*(within-cross)
                    self.assertGreaterEqual(squared_distance, 0)
                    self.assertEqual(squared_distance == 0, alpha[0] == 2 and omit is None,
                                     (active, alpha, omit, within, cross))
                    print(active, alpha, omit, draws, within, cross)


if __name__ == '__main__':
    unittest.main()
