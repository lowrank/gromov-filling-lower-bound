"""Exact checks of scalar claims in main.tex, using rational arithmetic only.

This verifies polynomial identities, signs and thresholds.
The geometric argument and function-space projection are proved in the text.
"""

from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without Python optimization flags.")


def atan(y):
    n = 16
    s = sum((-1) ** j * y ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return s, s + y ** (2 * n + 1) / (2 * n + 1)


a, b = atan(Q(1, 5))
c, d = atan(Q(1, 239))
p, P = Q("3.14159"), Q("3.14160")
assert p < 16 * a - 4 * d < 16 * b - 4 * c < P
B = Q(".292163")
assert 4 / p - 1 < 1 - 4 / p * (6 - p) / (2 + p) < 1 - 4 / P * (6 - P) / (2 + P) < B
assert 4 / (p * (1 - B)) < 2
assert 9 / (p**2 * (1 - B**2)) < Q(".997")
assert (4 / P) ** 3 > 2
assert Q(3, 4) * (198 + 64) * 2 < 400
print("Pi, distortion and auxiliary estimates passed")


def cubic_terms(y, z):
    # Positive powers with positive coefficients use y, negative terms use z.
    return (
        4 * y**3 + 36 * y**2 - 96 * z - 240,
        9 * y**3 + 42 * y**2 - 36 * z - 360,
        2 * y**3 + 52 * y**2 - 72 * z - 144,
        y**3 - 2 * z**2 + 12 * y - 24,
    )


def horner(coefs, x):
    v = Q(0)
    for a in reversed(coefs):
        v = x * v + a
    return v


# After multiplication by (2+pi)^2, each derivative factorization
# is a polynomial of degree at most 3 in pi and at most 6 in v.
# Equality at the grid below proves both identities.
for pi in map(Q, range(1, 5)):
    L = (6 - pi) / (2 + pi)
    left = (4 * pi - 12, 9 * pi - 30, 2 * pi - 20, pi - 2)
    right = cubic_terms(pi, pi)
    for v in map(Q, range(7)):
        for num, den, factored in (
            ((3, 1), (2, 1, 1), (1 - v**2) * horner(left, v)),
            (
                (3 - L, 4 + 2 * L, 1 - L),
                (1 + L, 4 - 2 * L, 3 + L),
                4 * v * (1 - v**2) / (2 + pi) ** 2 * horner(right, v),
            ),
        ):
            N, D = horner(num, v), horner(den, v)
            n = horner([i * a for i, a in enumerate(num) if i], v)
            h = horner([i * a for i, a in enumerate(den) if i], v)
            deriv = pi * (1 - v) * (D * D + v * N * N) - 2 * (1 + v) ** 2 * (
                D * (N + 2 * v * n) - 2 * v * N * h
            )
            assert deriv == factored
assert 4 * p - 12 > 0 and 9 * P - 30 < 0
assert 2 * (2 * P - 20) + 3 * (P - 2) < 0 and 16 * P - 64 < 0
assert cubic_terms(P, p)[0] < 0 and min(cubic_terms(p, P)[1:]) > 0
assert sum(cubic_terms(p, P)) > 0
print("Derivative factorizations and signs passed")

# tau < 1/2000, ell = 7 tau, eps = tau/100, H_0 = 10 tau.
T = Q(1, 2000)
D_over_tau = 4 * T / 343
assert (2 * P / 100 + D_over_tau) / (2 - T / 100) < Q(".04")
assert 7 + Q(800, 343) + Q(".04") < 10 and 7 * T < p / 4
assert Q(".866") ** 2 < Q(3, 4)
assert 3 / p + Q(".134") * 6 / (200 * p) < Q(".9563")
assert Q(".9563") ** 2 < 1 - B**2
assert Q("1.01") * Q(".29") ** 2 < B**2
assert 1 - B**2 - 101 * (4 * P / 2000) ** 2 > 0
assert 2 * P * (2000 * B**2 + 2 * P / 100 + 101 * (4 * P) ** 2 / 2000) < 1125
assert 2 * P * B**2 < 1125 * T
for t, coefficient, rhs, mass in [
    (".005", ".0933", "6.28290", ".62"),
    (".05", ".0906", "6.26720", ".465"),
]:
    t, coefficient, rhs, mass = map(Q, (t, coefficient, rhs, mass))
    q2 = Q("1.01") * t**2
    assert (B**2 - q2) / (1 - B**2) < coefficient
    assert 2 * p * (1 - q2) - 1125 * Q(1, 10**7) > rhs
    assert rhs > Q("6.225") + coefficient * mass
print("Arc width, determinant and area comparisons passed")
