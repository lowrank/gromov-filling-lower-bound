"""Second check by integer congruence and strict diagonal dominance.
Requires NumPy and python-flint. The rational upper bound on pi is proved
in Section 7. No numerical eigenvalue is used to certify a matrix.
"""

from flint import fmpz_mat, fmpz_poly

from fractions import Fraction as Q
import numpy as np
import json, gzip, sys


def fastpoly(v, p, B):
    a = v[:0:-1] + v
    b = p[:0:-1] + p
    ab = fmpz_poly(a) * fmpz_poly(b)
    m = len(v) + len(p) - 2
    e = abs(B**2 - ab[m]) + 2 * sum(abs(ab[i]) for i in range(m + 1, 2 * m + 1))
    u = sum(ab[len(v) - 1 + i] * x for i, x in enumerate(b))
    if not (v[0] > 0 and e < B**2 and B**4 - e**2 - 2 * p[0] * B**3 + B * u >= 0):
        raise ArithmeticError("bad angular weight")


def need(v):
    if not v:
        raise ValueError("failed")


def positive(A):
    n = A.nrows()
    v = np.array(A.tolist(), dtype=float)
    # Floating point chooses a change of basis. The test itself is integral.
    L = np.linalg.cholesky(v / np.max(abs(v)))
    C = np.rint(np.linalg.inv(L) * 2.0**41)
    P = fmpz_mat([[int(x) for x in row] for row in C])
    D = (P * A * P.transpose()).tolist()
    need(all(2 * row[i] > sum(map(abs, row)) for i, row in enumerate(D)))


def run(data):
    B, r, h, f, t, vecs, weights = [
        data[k] for k in ("B", "r", "h", "f", "ts", "profile", "poly")
    ]
    L = len(t)
    n = len(r) - 1
    J = range(L)
    odd = [2 * j + 1 for j in J]

    def ints(a):
        if type(a) is list:
            for x in a:
                ints(x)
        else:
            need(type(a) is int)

    ints([B, r, h, f, t, vecs, weights])
    need(
        B > 0
        and n > 0
        and L > 1
        and len(weights) == len(f) == len(vecs) == 2 * n
        and len(h) == n + 1
    )
    need(all(len(x) == L - 1 for x in h) and r[0] == 0 and r[-1] == B and t[0] == 0)
    q = sum(
        Q(h[-1][j - 1], B * odd[j]) + Q(t[j], 2 * B * odd[j] ** 3) for j in range(1, L)
    )
    count = 0
    for i, opts in enumerate(weights):
        k = i // 2
        z = k + i % 2
        delta = r[k + 1] - r[k]
        need(delta > 0 and 1 <= len(opts) <= 2)
        cap = 0
        b = [0] * L
        x = Q(f[i], B)
        if vecs[i]:
            cap, *w = vecs[i]
            need(len(w) == L and cap > 0 and r[k] > 0)
            P = fmpz_mat([[w[abs(j - a)] for a in J] for j in J])
            positive(P)
            positive(fmpz_mat([[cap * (i == j) for i in J] for j in J]) - P)
            m = [(L - j) * w[j] for j in J] + [0]
            b = [m[j] - m[j + 1] for j in J]
            x += sum(Q(b[j], odd[j] * L * r[k]) for j in J) - Q(b[0], L * B)
        q += x * Q(delta * (r[k] + r[k + 1] + r[z]), 6 * B * B)
        for end in range(1 + int(bool(cap))):
            v, p = opts[-1 if end else 0]
            fastpoly(v, p, B)
            v = v + [0] * (2 * L)
            C, S = [
                fmpz_mat([[v[abs(a - j)] + sg * v[a + j + 1] for a in J] for j in J])
                for sg in (1, -1)
            ]
            T = fmpz_mat(L, L)
            span = -((r[k] - B) * cap // r[k]) if end else 0
            T[0, 0] = L * delta * (f[i] + span)
            for j in range(1, L):
                T[0, j] = (
                    L * (r[z] * (h[k + 1][j - 1] - h[k][j - 1]) + delta * h[z][j - 1])
                    + b[j] * delta
                )
                T[j, 0] = L * delta * odd[j] * h[z][j - 1]
                T[j, j] = L * delta * t[j]
            R = C * T * S
            F = L * delta * B * B
            mat = fmpz_mat(
                [a + b for a, b in zip((C * F).tolist(), R.tolist())]
                + [a + b for a, b in zip(R.transpose().tolist(), (S * F).tolist())]
            )
            positive(mat)
            count += 1
    m = int(32 * q * 10**30 // 3141592653589793239)
    need(32 * q * 10**30 > m * 3141592653589793239)
    print("Integer congruences verified", count, "angular matrices")
    print("Floor of 10^18 times the action parameter", int(10**18 * q))
    print("Strict area bound in units of 10^-12", m)


if __name__ == "__main__":
    for fn in sys.argv[1:]:
        run(json.load(gzip.open(fn, "rt")))
