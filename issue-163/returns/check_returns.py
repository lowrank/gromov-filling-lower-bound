"""Exact checks of the rounding in returns.pdf and the phase arc in dual.pdf.

Python 3.9+ with the standard library. All inputs here are exact rational
numbers. The transport, topological and analytic results are written proofs.
"""

from fractions import Fraction as Q
from math import factorial


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def alternating(term, pairs):
    lo = sum((-1)**j * term(j) for j in range(2*pairs))
    return lo, lo + term(2*pairs)


def pi_bounds():
    def arctan_inverse(q):
        return alternating(lambda j: Q(1, (2*j+1)*q**(2*j+1)), 10)
    a, b = arctan_inverse(5)
    c, d = arctan_inverse(239)
    return 16*a-4*d, 16*b-4*c


def sine(x):
    require(0 < x < 1, "sine range")
    return alternating(lambda j: x**(2*j+1)/factorial(2*j+1), 5)


def cosine(x):
    require(0 < x < 1, "cosine range")
    return alternating(lambda j: x**(2*j)/factorial(2*j), 6)


def main():
    a, b = pi_bounds()
    lo, hi = Q("3.14159265358"), Q("3.14159265359")
    require(lo < a < b < hi, "Machin bounds")
    require(lo*Q(1188942, 599375) > Q("6.231777189"), "conditional bound")
    print("OK  conditional comparison from the mixed crossing test")

    # At y = 2v/pi test pi(1-y) sin(pi*y/2) - cos(pi*y/2).
    def phase(y, pi):
        x = pi*y/2
        s, t = sine(x)
        c, d = cosine(x)
        return pi*(1-y)*s-d, pi*(1-y)*t-c
    require(phase(Q(".25798"), hi)[1] < 0 < phase(Q(".25799"), lo)[0],
            "phase fraction")
    print("OK  0.25798 < 2 v_0 / pi < 0.25799")

    area = Q("6.231422973")
    for k, index in enumerate([6957, 15161, 25161, 36335, 48285, 60759, 73599, 86702], 2):
        p = Q(index, 100000)
        alpha_lo, alpha_hi = lo/(2*k), hi/(2*k)
        # The two sine arguments are between zero and one.
        upper = area/(2*lo)*(1-p) + sine(alpha_hi*p)[1]/sine(alpha_lo)[0]
        require(upper < 1, f"crossing comparison at k={k}")
        print(f"OK  k = {k}, beta_pi > 0.{index:05d}")
    z = hi/20
    require(lo/20*cosine(z)[0]/sine(z)[1] > area/(2*lo), "order comparison")
    print("OK  k >= 10 excluded by the angular order test")


if __name__ == "__main__":
    main()
