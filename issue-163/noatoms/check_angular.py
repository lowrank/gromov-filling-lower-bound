"""Rational enclosure checks for Theorem 6.1 and two example parameters.

No third-party imports. The analytic assertions are proved in atomless.pdf.
"""

from fractions import Fraction as Q
from math import factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def alternating(term, pairs):
    # The final term in the lower partial sum has negative sign.
    lower = sum((-1)**j * term(j) for j in range(2*pairs))
    return lower, lower + term(2*pairs)


def pi_bounds():
    def atan(n):
        return alternating(lambda j: Q(1, (2*j+1) * n**(2*j+1)), 10)
    a, b = atan(5)
    c, d = atan(239)
    return 16*a - 4*d, 16*b - 4*c  # Machin's formula


def sine(x):
    require(0 < x < 1, "outside series check range")
    return alternating(lambda j: x**(2*j+1) / factorial(2*j+1), 5)


def area_bounds(missing):
    # L = 1 - missing. Use sin(pi L) = sin(pi missing), in an increasing range.
    p = Q(missing)
    L = 1-p
    a, b = pi_bounds()
    require(0 < p < Q(1, 4), "requires a missing fraction below 1/4")
    lower = (2*a*L - 2*sine(b*p)[1])/L**2
    upper = (2*b*L - 2*sine(a*p)[0])/L**2
    return lower, upper


def check_root(target, lower, upper):
    # The expression in Theorem 6.1 is strictly decreasing in the missing fraction.
    lo = area_bounds(lower)
    hi = area_bounds(upper)
    require(hi[1] < Q(target) < lo[0], "failed area comparison")
    print(f"OK  For C = {target} the equality threshold for p lies in ({lower}, {upper})")


def main():
    lo, hi = pi_bounds()
    require(Q("3.1415926535") < lo < hi < Q("3.1415926536"), "pi enclosure")
    check_root("6.231422973", "0.089460941", "0.089460942")
    check_root("6.262985946", "0.056168158", "0.056168159")
    check_root("6.27", "0.045457837", "0.045457838")
    require(area_bounds("0.08946")[0] > Q("6.231422973"), "Theorem 6.1")
    print("OK  C <= 6.231422973 implies p > 0.08946")
    # The coefficient of the logarithmic tail is 4|b_k|/pi.
    # The model with a = 1/2 and b = 0 has |b_k| = 1/4.
    a, b = Q(1, 2), Q(0)
    moment = (a+b)/2
    require(Q("0.318309886") < 4*moment/hi < 4*moment/lo < Q("0.318309887"),
            "example tail coefficient")
    print("OK  The logarithmic coefficient for a = 1/2, b = 0 lies in (0.318309886, 0.318309887)")
    c = Q(1, 32)
    require(1-4*c >= Q(1, 2) and 8*c < 1 and 16*(c/2)**2 < c, "index constants")
    print("OK  Both uses of the index inequality absorb the scaled energy")


if __name__ == "__main__":
    main()
