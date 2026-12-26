"""Check the five finite-frequency constants of the signed-level comparison.
Uses only integer and rational arithmetic, Python 3.10 or later.
"""

from fractions import Fraction as Q
from math import isqrt


def check(test):
    if not test:
        raise ValueError("failed signed-level comparison")


def partial(q, count):
    return sum(Q((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(count))


# The alternating series in Machin's formula gives the strict upper bound.
upper = Q(355, 113)
check(16 * partial(5, 9) - 4 * partial(239, 8) < upper)


def comparison(n):
    d = 5 * n + 1
    w = []
    for k in range(n):
        x = 5 * (2 * k + 1 - n)
        w.append(isqrt((d * d - x * x) * (3 * d * d - x * x) ** 2))

    def correlation(m):
        return sum(a * b for a, b in zip(w, w[m:]))

    s = sum(Q(correlation(j), j**2) for j in range(1, n, 2)) / correlation(0)
    return 128 * s**2 / upper**3


def main():
    targets = (6225493828, 6254288501, 6268723525, 6275950469, 6279566300)
    for index, target in enumerate(targets):
        n = 320 * 2**index
        constant = comparison(n)
        check(constant * 10**9 > target)
        print(n // 2, "odd modes, comparison lower bound in units of 1e-9", target)
    check((Q(targets[0], 10**9) - Q(622441, 10**5)) > Q(108, 10**5))
    check(Q(targets[0], 10**9) > Q(622441, 10**5) * (1 + Q(13, 1000) ** 2))
    pi_lower = 16 * partial(5, 8) - 4 * partial(239, 9)
    check(2 * pi_lower > Q(622441, 10**5) * (1 + Q(97, 1000) ** 2))
    print("all comparisons verified")


if __name__ == "__main__":
    main()
