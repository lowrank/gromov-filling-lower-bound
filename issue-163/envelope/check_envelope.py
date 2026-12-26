"""Rational lower bounds for the angular envelope, before the covariance error.

Run with Python 3.10 or later, standard library only.
"""

from fractions import Fraction as Q
from math import isqrt


def check(test):
    if not test:
        raise ValueError("failed envelope comparison")


def arctan(q, count):
    return sum(Q((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(count))


PI_UPPER = 16 * arctan(5, 15) - 4 * arctan(239, 12)
PI_LOWER = 16 * arctan(5, 14) - 4 * arctan(239, 13)


def weights(n):
    d = 100 * n + 31
    w = []
    for i in range(n):
        x = (2 * i + 1 - n) * 100
        y = d * d - x * x
        # sqrt(1-t^2)(1-0.436 t^2 + 0.05 t^4 - 0.054 t^6)
        p = 1000 * d**6 - 436 * x**2 * d**4 + 50 * x**4 * d**2 - 54 * x**6
        check(p > 0 and y > 0)
        w.append(isqrt(y * p * p))
    return w


def correlations(x, y, count):
    # Return sums x[i]*y[i+k] for 0<=k<count. All entries nonnegative.
    check(min(x) >= 0 and min(y) >= 0 and len(y) >= count)
    bits = (len(x) * max(x) * max(y)).bit_length()
    unit = max(1, (bits + 7) // 8)

    def pack(v):
        return int.from_bytes(b"".join(i.to_bytes(unit, "little") for i in v), "little")

    p = pack(x[::-1]) * pack(y)
    s = (p >> (8 * unit * (len(x) - 1))) % (1 << (8 * unit * count))
    raw = s.to_bytes(count * unit, "little")
    return [int.from_bytes(raw[j : j + unit], "little") for j in range(0, len(raw), unit)]


def evaluate(n):
    check(n >= 4 and n % 2 == 0)
    z = Q(139, 50 * n)
    t = (1 - z) / (1 + z)
    N, D = t.numerator, t.denominator
    w = weights(n)
    hist = correlations(w, w, n)
    check(hist[0] == sum(x * x for x in w))
    h = n // 2
    unit = 1 << 90
    a = [unit]
    b = []
    for j in range(4 * n + h - 1):
        u, v = N * (2 * j + 1), D * (2 * j + 2)
        b.append(a[-1] * (v - u) // v)
        a.append(a[-1] * u // v)
    inner = correlations(a[: 4 * n], b, h)
    total = sum(Q(hist[2 * k + 1] * inner[k], 2 * k + 1) for k in range(h))
    total /= unit**2 * hist[0]
    raw = 32 * total**2 / ((1 + z) * PI_UPPER)
    # Use a rational coefficient alpha in the potential.
    alpha = Q(isqrt((raw / (2 * PI_UPPER * (1 - z)) * 10**24) // 1), 10**12)
    term = Q(isqrt((2 * PI_LOWER * raw * (1 - z) * 10**24) // 1), 10**12)
    value = 2 * alpha * term - 2 * PI_UPPER * alpha**2 * (1 - z)
    return z, alpha, value


def main():
    targets = {
        114: 6224645697881,
        128: 6231037524597,
        160: 6241452847481,
        320: 6262304889443,
        640: 6272741563399,
        1280: 6277962553151,
        2560: 6280573709836,
    }
    for m, target in targets.items():
        z, alpha, value = evaluate(2 * m)
        check(value * 10**12 > target)
        check((value.numerator * 10**12 - 1) // value.denominator == target)
        print(
            "odd modes",
            m,
            "z",
            z,
            "alpha * 1e12",
            int(alpha * 10**12),
            "strict bound * 1e12",
            target,
            flush=True,
        )
    a = Q(622441, 100000)
    val = Q(targets[160], 10**12)
    check(val - a > Q(17042, 10**6))
    check(val > a * (1 + Q(52, 1000) ** 2))
    check(2 * PI_LOWER > a * (1 + Q(97, 1000) ** 2))
    print("All comparisons verified")


if __name__ == "__main__":
    main()
