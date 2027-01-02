"""Evaluate the rational expressions in Config.lean and Schedule.lean."""
from fractions import Fraction as Q
from math import comb
from decimal import Decimal, localcontext


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 15
        return Decimal(x.numerator) / Decimal(x.denominator)


def values(name, degrees, cols, lanes, helpers, copy_degree, claims, points, calls):
    # Fibonacci.registered_10_13 and Payment.payment_config.
    p = 2**31 - 1
    radix = 2**256
    a = Q((radix + p**5 - 1) // p**5, radix)
    b = a**2
    c = a / (1 - p*a)
    cap = 469
    k0, k1, k2 = 30488541178539, 22956078063841, 5807341176865
    rows = [
        cap * (copy_degree*a)**2, (lanes-1)*cap*a, 10*cap*a, helpers*cap*a,
        cap*a, 10*degrees*cap*a, comb(cap, 2)*(1024*c)**points,
        ((cols-1)*k0 + 2*cap)*b, claims*cap*a, (k1+6*cap)*b, (k2+6*cap)*b,
        Q(comb(25487, 21), comb(2097152, 21)), 40*a, a, 12*a,
    ]
    assert max(rows) == rows[11]
    factor = max(1, (a*p**5)**max(10, 2*(cols-1)), (c*(p**5-p))**points)
    submission = sum(rows) + 9*(rows[2]+rows[5]) + 5*rows[14] + calls*rows[0]
    j = Q(comb(calls, 2) + calls*(calls+1), radix)
    error = factor*submission+j
    print(name, 'factor-1', decimal(factor-1), 'limit', decimal(max(rows)),
          'submission', decimal(submission), 'error', decimal(error))


if __name__ == '__main__':
    values('Fibonacci', 12, 4, 5, 0, 0, 5, 2, 1623)
    values('Payment v2', 27, 30, 33, 4, 3892, 7, 3, 1369)
