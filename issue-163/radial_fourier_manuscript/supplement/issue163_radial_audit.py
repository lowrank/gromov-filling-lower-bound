"""Independent check via the Schur complement and integer congruences."""

import gzip, json, sys
from fractions import Fraction as Q
import numpy as np
from flint import fmpz_mat, fmpz_poly


def require(ok):
    if not ok:
        raise ValueError("verification failed")


def matrix(data):
    return fmpz_mat([[int(x) for x in row] for row in data])


def positive(A):
    # Only use floating point to guess a basis for diagonal dominance.
    n = A.nrows()
    X = np.array(A.tolist(), dtype=float)
    L = np.linalg.cholesky(X / np.max(np.abs(X)))
    P = matrix(np.rint(np.linalg.inv(L) * 2**40))
    D = P * A * P.transpose()
    require(A == A.transpose())
    for i in range(n):
        require(D[i, i] > sum(abs(D[i, j]) for j in range(n) if j != i))


def audit(file):
    with gzip.open(file, "rt") as src:
        d = json.load(src)
    B = d["B"]
    require(type(B) is int and B > 0)
    for key in ("r", "f", "ts"):
        require(all(type(x) is int for x in d[key]))
    require(all(type(x) is int for row in d["h"] for x in row))
    r = [Q(x, B) for x in d["r"]]
    modes = list(range(1, 2 * len(d["ts"]), 2))
    n = len(r) - 1
    require(r[0] == 0 and r[-1] == 1 and n > 0)
    require(len(d["f"]) == len(d["poly"]) == 2 * n and d["ts"][0] == 0)
    require(len(d["h"]) == len(r) and all(len(row) == len(modes) - 1 for row in d["h"]))
    total = sum(
        Q(x, B * j) + Q(y, 2 * B * j**3)
        for x, y, j in zip(d["h"][-1], d["ts"][1:], modes[1:])
    )
    for k in range(n):
        a, b = r[k : k + 2]
        require(b > a)
        u, y = (Q(x, B) for x in d["f"][2 * k : 2 * k + 2])
        # Simpson's rule for a quadratic
        total += (b - a) * (a * u + b * y + (a + b) * (u + y)) / 6
        for offset, radius in enumerate([a, b]):
            v, p = d["poly"][2 * k + offset]
            require(all(type(x) is int for x in v + p) and v[0] > 0)
            V = fmpz_poly(v[:0:-1] + v)
            P = fmpz_poly(p[:0:-1] + p)
            m = len(v) + len(p) - 2
            E = fmpz_poly([0] * m + [B**2]) - V * P
            norm = sum(map(abs, E.coeffs()))
            require(
                norm < B**2
                and (p[0] * B**2 + int((P * E)[m + len(p) - 1])) * B + norm**2 <= B**4
            )

            def coeff(i):
                return V[len(v) - 1 + i // 2] if abs(i) // 2 < len(v) else 0

            C = matrix([[coeff(j + i) + coeff(j - i) for i in modes] for j in modes])
            S = matrix([[coeff(j - i) - coeff(j + i) for i in modes] for j in modes])
            delta = int((b - a) * B)
            T = np.diag(np.array(d["ts"], dtype=object) * delta)
            T[0, 0] = int([u, y][offset] * B * delta)
            for i, j in enumerate(modes[1:], 1):
                p0, p1 = [w[i - 1] for w in d["h"][k : k + 2]]
                h = (p0, p1)[offset]
                T[i, 0] = j * h * delta
                T[0, i] = h * delta + int(radius * B) * (p1 - p0)
            U = C * matrix(T)
            positive(C * (B**4 * delta**2) - U * S * U.transpose())
    print("radial intervals", n, "modes", len(modes), "checked matrices", 2 * n)
    print(
        "floor of area bound times 10^12 using pi < 355/113",
        int(total * 32 * 113 * 10**12 // 355),
    )
    return total


if __name__ == "__main__":
    audit(sys.argv[1])
