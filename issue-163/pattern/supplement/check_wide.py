"""Lower matrix bounds, exact changes of primitive, and the cubic interpolation."""

from fractions import Fraction as Q
from math import isqrt
import gzip
import json
import sys

from check_pole import check, row, area_floor
from check_joint import upper_schur
from compress import load_base, run

S = 10**28


def select(rec, m, star):
    w, U = rec
    p = len(U) // 2 - 1
    check(1 <= m < p)
    ix = list(range(m))
    if star:
        ix.append(p - 1)
    ix += [p + i for i in ix] + [2 * p, 2 * p + 1]
    return w, [[U[i][j] for j in ix] for i in ix]


def coefficients(rec):
    # Lower bound on [I B]^t A^{-1} [I B] - diag(0,D), U/w=[A B; B^t D].
    w, U = rec
    n = len(U) - 2
    size = 2 * n + 2
    M = [v[:n] + [0] * (n + 2) for v in U[:n]]
    for i in range(n):
        M.append([w * int(i == j) for j in range(n)] + [0] * (n + 2))
    for v in U[n:]:
        M.append(v[:n] + [0] * n + v[n:])
    for k in range(n):
        d = M[k][k]
        check(d > 0)
        for i in range(k + 1, size):
            y = M[i]
            x = y[k]
            for j in range(k + 1, i + 1):
                y[j] -= x * M[j][k] // d
            y[i] += size  # Round this Schur complement upwards.
    L = [
        [(-S * M[max(i, j)][min(i, j)]) // w - (n + 2) * int(i == j) for j in range(n, size)]
        for i in range(n, size)
    ]
    r = {0: n, n // 2: n + 1}

    def triple(i, j):
        b = (L[i][r[j]] if j in r else 0) + (L[j][r[i]] if i in r else 0)
        c = L[r[i]][r[j]] if i in r and j in r else 0
        return L[i][j], b, c

    return [[triple(i, j) for j in range(n)] for i in range(n)]


def lift(H, m, data, knots, i, dt):
    # Columns and rows ordered as the other coordinates, v, Xv, iYv.
    n = len(H)
    p = n // 2
    ix = [j for j in range(n) if j not in (0, p)] + [0, p]
    M = [[Q(0) for v in range(n + 4)] for u in range(n + 4)]
    for u in range(n):
        for v in range(n):
            M[u][v] = Q(H[ix[u]][ix[v]], S)
    for j in range(1, m):
        a, b = ix.index(j), ix.index(p + j)
        M[a][b] -= Q(dt[j - 1], data["B"])
        M[b][a] -= Q(dt[j - 1], data["B"])
    if i >= 4:
        k, side = divmod(i, 2)
        r = data["r"]
        D = r[k + 1] - r[k]

        def val(l):
            return Q(knots[k + side][l], data["B"])

        def slope(l):
            return Q((knots[k + 1][l] - knots[k][l]) * r[k + side], D * data["B"])

        def put(a, b, f, kind=0):
            u, v = ix.index(a), ix.index(b)
            if kind:
                check(v >= n - 2)
                v += 2 * kind
            M[u][v] += f
            M[v][u] += f

        # h, g and k occur in that order in each knot record.
        # put(a,b,f,t) adds a symmetric entry in block t of the lift.
        for j in range(p):
            freq = 2 * j + 1 if j < m else 1
            if j:
                h = val(j - 1)
                put(0, p + j, -h - slope(j - 1))
                put(j, p, -freq * h)
            g, s = val(m + j), slope(m + j)
            put(1, p + j, -g)
            put(p + j, 0, (g + s) / 9)
            put(j, p, freq * g / 9)
            put(p + j, 0, -s, 1)
            put(j, p, -freq * g, 1)
            if j:
                put(p + j, p, -3 * g, 2)
            if 0 < j < m:
                a = val(2 * m + j)
                put(j, p + 1, a)
                put(j, p, -3 * a, 1)
                put(j, 0, -slope(2 * m + j), 2)
                put(p + j, p, -freq * a, 2)
    return [
        [int(x * S // 1) - (n + 4) * int(u == v) for v, x in enumerate(row_)]
        for u, row_ in enumerate(M)
    ]


def cubic(left, right, m, data, knots, i, dt):
    L, R = coefficients(select(left, m, i >= 4)), coefficients(select(right, m, i >= 4))
    n = len(L)

    def part(f):
        return [[f(*L[u][v], *R[u][v]) for v in range(n)] for u in range(n)]

    A = lift(part(lambda a, b, c, d, e, f: a), m, data, knots, i, dt)
    D = lift(part(lambda a, b, c, d, e, f: d), m, data, knots, i + 1, dt)
    B = part(lambda a, b, c, d, e, f: b - e + f)
    C = part(lambda a, b, c, d, e, f: b + c - e)
    ix = [j for j in range(n) if j not in (0, n // 2)] + [0, n // 2]
    out = []
    for u in range(n + 4):
        z = []
        for v in range(n + 4):
            a, d = A[u][v], D[u][v]
            b, c = 2 * a + d, a + 2 * d
            if u < n and v < n:
                b += B[ix[u]][ix[v]]
                c += C[ix[u]][ix[v]]
            z.append((3 * a, b, c, 3 * d))
        out.append(z)
    return out


def vertices(r, B, N):
    # Tangents at (1-t^2,2t)/(1+t^2), t=l/N. Reflect in both axes.
    x = r
    for l in range(N):
        h = N * N + l * (l + 1)
        for sign in (1, -1):
            X = x**3 * h + 3 * B * (B * B - x * x) * sign * (N * N - l * (l + 1))
            Y = 3 * B * (B * B - x * x) * (2 * l + 1) * N
            yield X, Y, 9 * B**2 * x * h
