"""Exact rational evaluations for the default masked gadget templates."""
from fractions import Fraction
from decimal import Decimal, localcontext, ROUND_CEILING

B = 2**256
f = (2**31 - 1)**5
alpha = Fraction(-(-B // f), B)
assert alpha.numerator * (B // alpha.denominator) == 2535301206359416914826800145153

# Columns, base columns, links, proof length after the folded slot correction.
templates = {
    "allowlist": (30, 27, 0, 61548),
    "claim": (32, 27, 1, 64788),
    "preimage": (30, 27, 0, 61548),
    "range_check": (39, 36, 0, 65184),
}


def slots(depth):
    return 2 - 19 + sum(min(19, 2**i) for i in range(1, depth))


def counts(cols, base, links, size):
    k, log_blowup, active = 10, 14, 922
    n_ch, ood, tries, blocks = 17, 2, 16, 8
    depth = k + log_blowup - 2
    free = 2**k - active - 1
    assert free == 5 * (3 + ood) + 4 * 19
    nodes = 2 * slots(depth) + slots(depth - 2) + 2
    header = 16 + 64 + 5 * (n_ch + k + 1) + 20
    messages = k * 28 * 20 + (3 + ood) * cols * 20 + 40 + 480 + 32 + 64 * 40
    opening = 16 * base + 80 * (cols - base) + 256
    assert size == header + messages + 19 * (opening + 20) + 32 * nodes + 480
    c = (cols - 3) * free + 3 * 2**k
    r = 2 * (n_ch + k - 4) + ood * tries + 2 + 2 * (cols - 1) + 1 + 5
    t = 4 + blocks + 4 + 2 * (k - 4)
    m = 256 * c + 9 * 2**depth + 13 + 2 * (r + t)
    assert (slots(depth), slots(depth - 2) + 2) == (336, 300)
    return c, m, links


def bound(c, m, links, requests, a, q, checked):
    n = 8 * requests
    one = Fraction((4 + m)**2 + 4 * (1 + a + m + q) + m**2 + m * (a + q), B)
    one += c * Fraction(B % f, B)**256 + 2 * (2 * links + 1) * alpha
    pairs = Fraction(n * (n - 1) // 2 * (4 + m) * (4 + 2 * m + 2 * q), B)
    return n * one + pairs + (Fraction(28 * requests, B) if checked else 0)


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 50
        for name, fields in templates.items():
            c, m, links = counts(*fields)
            print(name, c, m, links)
            for power in (20, 40):
                for budget in (64, 80):
                    x = bound(c, m, links, 2**power, 1, 2**budget, False)
                    y = bound(c, m, links, 2**power, 1, 2**budget, True)
                    assert y - x == Fraction(28 * 2**power, B)
                    value = Decimal(y.numerator) / Decimal(y.denominator)
                    # Verify the displayed upper endpoint against the exact rational.
                    unit = Decimal(1).scaleb(value.adjusted() - 7)
                    upper = value.quantize(unit, rounding=ROUND_CEILING)
                    assert Fraction(upper - unit) < x <= y <= Fraction(upper)
                    print(power, budget, f"{upper:.7E}", f"{-value.ln()/Decimal(2).ln():.6f}")
