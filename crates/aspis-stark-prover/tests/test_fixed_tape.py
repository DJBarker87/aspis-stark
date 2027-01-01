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


if __name__ == '__main__':
    unittest.main()
