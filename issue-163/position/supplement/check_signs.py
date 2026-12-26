"""Optional consistency check, independent of the certificate decision.
Evaluate the product rule for all the one-sided positions in use, with
one reproducible sample of integer covectors and position at each end.
Compare to the lifted quadratic form, allowing only its proved rounding error.
"""

from check_position import lift, S, load_base
from fractions import Fraction as Q
import json, gzip, random

rng = random.Random(163)
d, _ = load_base()
B = d["B"]
with gzip.open("position.json.gz") as f:
    z = json.load(f)
m = z["m"]
p = m + 1
n = 2 * p
v = z["knots"]
r = d["r"]


def det(x, y):
    return x[0] * y[1] - x[1] * y[0]


def add(*pairs):
    return tuple(sum(f * x[i] for f, x in pairs) for i in (0, 1))


def rot(x):
    return (-x[1], x[0])


def vec():
    return (rng.randrange(-100, 101), rng.randrange(-100, 101))


# P and U denote the two covector lists before the complex rotation.
for i in range(4, 2 * (len(r) - 1)):
    l, t = divmod(i, 2)
    a = l + t
    X, Y = vec()
    P = [vec() for j in range(p)]
    U = [vec() for j in range(p)]
    dr = P[0]
    dth = U[0]
    # dx is the derivative of x_3-r/9. dth is r times the angle differential.
    dx = add((1, P[1]), (3 * Y, dth), (-Q(1, 9), dr))
    dy = add((1, U[1]), (-3 * X, dth))
    val = [Q(x, B) for x in v[a]]
    der = [Q((x - y) * r[a], (r[l + 1] - r[l]) * B) for x, y in zip(v[l + 1], v[l])]
    area = 0
    for j in range(p):
        freq = 1 if j == m else 2 * j + 1
        if j:
            area += (val[j - 1] + der[j - 1]) * det(dr, U[j]) + val[j - 1] * freq * det(
                P[j], dth
            )
        f = val[m + j]
        df = der[m + j]
        area += det(add((df * (X - Q(1, 9)), dr), (f, dx)), U[j]) + f * (
            X - Q(1, 9)
        ) * freq * det(P[j], dth)
        if 0 < j < m:
            k = val[2 * m + j]
            dk = der[2 * m + j]
            area += det(add((dk * Y, dr), (k, dy)), P[j]) - k * Y * freq * det(U[j], dth)
    # Compare after rotating each U by a clockwise quarter turn.
    T = P + [(b, -a) for a, b in U]
    pair = [T[0], T[p]]
    slots = (
        T[1:p]
        + T[p + 1 :]
        + pair
        + [add((X, y)) for y in pair]
        + [add((Y, rot(y))) for y in pair]
    )
    M = lift([[0] * n for _ in range(n)], m, d, v, i)
    actual = Q(
        sum(
            z * (s[0] * x[0] + s[1] * x[1])
            for row, s in zip(M, slots)
            for z, x in zip(row, slots)
        ),
        S,
    )
    slack = -2 * area - actual
    assert 0 <= slack <= Q(2 * (n + 4) * sum(x * x + y * y for x, y in slots), S)
print(
    "Checked lifted forms by independent exact product-rule calculation at all 284 positions in use."
)
