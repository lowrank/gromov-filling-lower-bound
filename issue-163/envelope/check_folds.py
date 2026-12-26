"""Rational estimates for Theorem 6.1, verified at the worst endpoint k=512.

The t coordinate is arclength. Every upper bound used for a derivative or
excess area is nonincreasing in k. Radius always refers to the Fourier radius.
"""

from fractions import Fraction as Q

from check_envelope import PI_UPPER as pi, check


def estimates(k):
    check(k >= 512)
    e = Q(1, k**2)
    lengths = [Q(100, k), 100 * k, 100 * e]
    radii = [Q(100, k), 20 * e, 20 * e]

    def profile(t_derivative, angular_derivative, metric_radius):
        check(t_derivative**2 + (angular_derivative / metric_radius) ** 2 < 1)
        check(angular_derivative < 1)

    # Polar disk, then both types of annulus, then the short connector.
    check((pi**2 / 4 + 1) / (200 * k) ** 2 < 1 and e / 2 < 1)
    dr = (5 * e / 2) / lengths[0]
    check(8 * Q(1, k) * 2 * dr / e == Q(2, 5))
    profile(pi / 2 * dr + Q(2, 5), 3 * e + Q(24, k), radii[0])
    dr = (5 * e / 2) / lengths[1]
    check(2 * pi * k**3 * dr == pi / 20)
    profile(pi / 2 * dr + pi / 20, 6 * e, radii[1])
    profile((3 * pi / 2 + 8) / 100, 8 * e, radii[2])
    # sin(x) >= x - x^3 / 6 and pi >= 3.
    check(Q(3, 4) * (8 - 8**3 * e**2 / 6) > 3)

    # Lower bound on the coefficient at every maximizing pair.
    low = 2 / pi * Q(1, 4) * (8 - e) - pi * e
    check(low > pi * e + (8 + e) / 16 + Q(1, 2))

    # Normalized area upper bound, reserving 1/k for smoothing.
    extra = radii[0] ** 2 / 2 + Q(1, k)
    for count, length, radius in zip([2 * k, 1, 1], lengths, radii):
        extra += count * length * radius
    check(k * extra < 23000)
    area = 1 + Q(23000, k)
    positive = Q(k, 4) - pi * e - area
    check(positive - pi > Q(k, 8))
    check(2 * positive > Q(k, 4))
    return area, positive


if __name__ == "__main__":
    for k in (512, 4096, 2**20, 2**32):
        area, positive = estimates(k)
        print("k", k, "normalized area <", area, "each error integral >", k // 8)
    print("All comparisons verified")
