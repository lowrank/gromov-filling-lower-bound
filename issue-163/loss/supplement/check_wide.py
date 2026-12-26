"""Integer and rational checks for the retuned position-dependent correction.
Run python3 -B check_wide.py 5 from this directory.
The optional argument sets the number of parallel workers.
"""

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


def bound(H, points):
    # Eliminate all but the six slots for (v,Xv,iYv).
    A = upper_schur(H, len(H) - 6)

    def matrix(X, Y, d):
        def scalar(i, j):
            return -(
                A[i][j] * d * d
                + (A[i + 2][j] + A[i][j + 2]) * d * X
                + A[i + 2][j + 2] * X * X
                + A[i + 4][j + 4] * Y * Y
            )

        a, b, c = scalar(0, 0), scalar(0, 1), scalar(1, 1)
        h = -Y * ((A[0][5] - A[4][1]) * d + (A[2][5] - A[4][3]) * X)
        check(min(a, c) > 0 and a * c >= h * h)
        s = isqrt(a * c - h * h)
        return -((s - b) // (d * d)), (b + s) // (d * d)

    bounds = [matrix(*v) for v in points]
    upper = min(y for x, y in bounds)
    check(max(x for x, y in bounds) <= upper)
    return upper


def correction(data, records, params, flux=None):
    B, r = data["B"], data["r"]
    m, knots, N = params["m"], params["knots"], params["N"]
    check(type(m) is int and type(N) is int and m >= 2 and N > 0)
    check(len(knots) == len(r))
    for z in knots:
        row(z, 3 * m)
    check(all(not any(z) for z in knots[:3]))
    dt = params["dt"]
    row(dt, m - 1)
    if flux is not None:
        check(len(flux) == len(r) - 1)
        for v in flux:
            row(v, 7)
        check(all(not any(v) for v in flux[:2]))
    controls = []
    delta = 0
    for k, (x, y) in enumerate(zip(r, r[1:])):
        i = 2 * k

        if k >= 2:
            check(min(data["pole"][i : i + 2]) > 0)
        C = cubic(records[i], records[i + 1], m, data, knots, i, dt)
        points = list(vertices(x, B, N)) if k >= 2 else [(0, 0, 1)]
        halves = (
            (8, 0, 0, 0),
            (4, 4, 0, 0),
            (2, 4, 2, 0),
            (1, 3, 3, 1),
            (0, 2, 4, 2),
            (0, 0, 4, 4),
            (0, 0, 0, 8),
        )
        g = []
        for a, b, c, d in halves:
            H = [[a * w + b * t + c * u + d * v for w, t, u, v in line] for line in C]
            if flux is not None and k >= 2:
                # The added density is lambda*(-[P1,Q3]+3X[P1,Q1]).
                # Row m is Q3. The last six rows start with P1,Q1,XP1.
                v = len(H) - 6
                lam = flux[k][len(g)]
                H[m][v] += lam
                H[v][m] += lam
                H[v + 1][v + 2] -= 3 * lam
                H[v + 2][v + 1] -= 3 * lam
            g.append(bound(H, points))
        controls.append([g[:4], g[3:]])
        for a, b, f in ((2 * x, x + y, g[:4]), (x + y, 2 * y, g[3:])):
            delta += (b - a) * sum(((4 - j) * a + (j + 1) * b) * v for j, v in enumerate(f))
    gain = Q(delta, 20 * (2 * B) ** 2 * (24 * S))
    boundary = sum(Q(knots[-1][j - 1], B * (2 * j + 1)) for j in range(1, m))
    boundary += sum(Q(t, 2 * B * (2 * a + 3) ** 3) for a, t in enumerate(dt))
    return gain + boundary, Q(knots[-1][m - 1], B), controls


def verify(jobs):
    with gzip.open("tuned.json.gz") as source:
        params = json.load(source)
    data, shifts = load_base()
    base, c, records = run(data, shifts, params["m"], jobs)
    q, p, controls = correction(data, records, params)
    check(c + p >= 0)
    value = area_floor(base + q, c + p)
    print("Strict area bound in units of 10^-12", value)
    check(value >= 6224401087471)
    with gzip.open("controls.json.gz") as f:
        check(controls == json.load(f))
    print("All scalar controls rebuilt and verified")


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
