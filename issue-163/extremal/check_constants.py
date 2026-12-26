"""Exact rational checks for the rounded thresholds in extremal.pdf and chords.pdf.

Run with Python 3.9 or later. The lower area input in the conditional example
is a parameter. Its separate certificate is in issue-163/coupled_pole.
"""

from fractions import Fraction as Q
from math import factorial


def alternating_bounds(term, pairs):
    # The alternating sum through 2*pairs terms ends on a negative term.
    partial = sum((-1)**j * term(j) for j in range(2*pairs))
    return partial, partial + term(2*pairs)


def atan_bounds(n):
    return alternating_bounds(lambda j: Q(1, (2*j+1) * n**(2*j+1)), 10)


def pi_bounds():
    # Machin's formula. The arctangent terms decrease on these arguments.
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return 16*a - 4*d, 16*b - 4*c


def trig_bounds(x, offset):
    # offset 0 gives cosine and 1 gives sine.
    if not 0 < x < 1 or offset not in (0, 1):
        raise ValueError("The series check needs an argument in (0, 1).")
    return alternating_bounds(
        lambda j: x**(2*j+offset) / factorial(2*j+offset), 5
    )


def threshold(k, lo, hi):
    # Bound numerator and denominator separately on the first quadrant.
    x, y = lo/(2*k), hi/(2*k)
    s0, s1 = trig_bounds(x, 1)[0], trig_bounds(y, 1)[1]
    c0, c1 = trig_bounds(y, 0)[0], trig_bounds(x, 0)[1]
    if min(s0, c0) <= 0:
        raise ArithmeticError("Trigonometric enclosure lost positivity.")
    return lo**2 * c0 / (k*s1), hi**2 * c1 / (k*s0)


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)
    print("OK", description)


def main():
    lo, hi = pi_bounds()
    check(Q("3.1415926535") < lo < hi < Q("3.1415926536"), "bounds for pi")
    for k in (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16):
        low, high = threshold(k, lo, hi)
        places = 10**9
        m = int(low*places)
        check(
            Q(m, places) < low < high < Q(m+1, places),
            f"k = {k:2d}, threshold between {m//places}.{m%places:09d} "
            f"and {(m+1)//places}.{(m+1)%places:09d}",
        )
    check(threshold(10, lo, hi)[0] > Q("6.231422973"), "first order example")
    check(threshold(16, lo, hi)[0] > Q("6.262985946"), "second order example")

    # Extremal, Proposition 11.1, under the extra hypothesis C <= 6.231422973.
    sqrt3_lo = Q("1.73205080756")
    check(0 < sqrt3_lo and sqrt3_lo**2 < 3, "lower enclosure for sqrt(3)")
    deficit = 1 - Q("6.231422973")/(2*lo)
    check(16*deficit/hi > Q("0.041956"), "atomless case forces variation above 0.041956")
    atom_coeff = Q(1, 12) + 2*hi/(9*sqrt3_lo)
    check(deficit/atom_coeff > Q("0.016937"), "relative deficit divided by atom coefficient exceeds 0.016937")

    # The first polynomial is strictly increasing on [3/4, 1].
    L = Q("0.761667")
    check(2*L**2*(L-Q(3, 4)) < (1-L)**3, "mean separation exceeds 0.761667 pi")

    # This comparison uses the extra angular-deficit hypothesis in chords.pdf.
    area_input = Q("6.224080170559")
    h = Q("0.0114374")
    check(0 < 12*(1-area_input/(2*hi))/lo**2 < h, "conditional angular input")
    z = 1-Q("0.82906")
    # (1-z)z^6 increases and the right hand side decreases up to z = 1/4.
    check(
        (1-z)*z**6 > 2*h**2*(Q(1, 4)-z),
        "conditional mean separation exceeds 0.82906 pi",
    )


if __name__ == "__main__":
    main()
