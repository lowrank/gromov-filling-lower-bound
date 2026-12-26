"""Check the signed-level comparison before the Pfaffian error.
Run with Python 3.10 or later. Only integer and rational arithmetic is used.
"""

from math import isqrt
from fractions import Fraction as Q


def check(test):
    if not test:
        raise ValueError("failed Clairaut comparison")


def arc(z, n):
    return sum(Q((-1) ** i, (2 * i + 1) * z ** (2 * i + 1)) for i in range(n))


# Machin's identity with alternating-series bounds.
PI_LOWER = 16 * arc(5, 14) - 4 * arc(239, 13)
PI_UPPER = 16 * arc(5, 15) - 4 * arc(239, 14)


def weights(n):
    d = 25 * n + 8
    w = []
    for k in range(n):
        x = 25 * (2 * k + 1 - n)
        a = 500 * d**6 - 229 * d**4 * x**2 + 28 * d**2 * x**4 - 22 * x**6
        check(a > 0 and d > abs(x))
        w.append(isqrt((d * d - x * x) * a * a))
    return w


def comparison(n):
    check(n >= 2 and n % 2 == 0)
    w = weights(n)
    c = [sum(x * y for x, y in zip(w, w[j:])) for j in range(n + 1)]
    total = Q(0)
    for j in range(1, n, 2):
        v = c[j - 1] + c[j + 1]
        total += Q(v * (4 * c[j] - v), j * j)
    check(total > 0)
    return 4 * total / (PI_UPPER * c[0] ** 2)


def main():
    targets = {
        112: 6224082388376,
        113: 6224604525501,
        114: 6225117518031,
        128: 6231459069203,
        160: 6241791815380,
        320: 6262476106903,
        640: 6272827606437,
        1280: 6278005683455,
        2560: 6280595302219,
    }
    for modes, target in targets.items():
        value = comparison(2 * modes)
        check(value * 10**12 > target)
        check((value.numerator * 10**12 - 1) // value.denominator == target)
        print(modes, "odd modes, comparison in units of 1e-12", target, flush=True)
    area = Q(622441, 10**5)
    value = Q(targets[160], 10**12)
    check(value - area > Q(1738, 10**5))
    check(value > area * (1 + Q(52, 1000) ** 2))
    check(value - area > PI_UPPER * Q(55328, 10**7))
    check(2 * PI_LOWER - area > PI_UPPER * Q(1870, 10**5))
    print("All comparisons verified")


if __name__ == "__main__":
    main()
