"""Exact lower bounds for the last inequality in Appendix A."""
from fractions import Fraction
from math import comb


def balanced(count, total, f):
    """Minimum of sum f(x_i) at fixed nonnegative integral sum, for convex f."""
    q, r = divmod(total, count)
    return (count - r) * f(q) + r * f(q + 1)


v, d = 23, 137
construction = 8**3 + 3 * comb(8, 2) * 8
floors = []
for t in range(construction - 139, v * d // 3 + 1):
    z = comb(v, 3) - t
    pair_term = balanced(comb(v, 2), 3 * z, lambda a: a * (a - 1))
    slack_term = balanced(v, v * d - 3 * t,
                          lambda s: Fraction(4 * (94 + s)**2, 22 * (1 + s)))
    lower = pair_term - 126 * z + 6 * comb(v, 4) + slack_term
    floors.append(lower // 1)
    print(t, lower, lower // 1)

if floors != [2659, 5095, 7531, 9967, 12404, 14840]:
    raise SystemExit("Unexpected Appendix A bounds")
