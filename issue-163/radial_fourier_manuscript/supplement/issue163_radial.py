"""Exact radial Fourier certificate and hemisphere diagnostic, Python 3.10+.
All decisions use integers or fractions. Run with the .json.gz file as argument.
"""

from fractions import Fraction as Rat
import json, gzip, sys
from math import isqrt

Q = Rat


def need(x):
    if not x:
        raise ArithmeticError("invalid certificate")


def poly(v, p, B):
    # coefficients at 0,1,... of symmetric Laurent polynomials
    need(v[0] > 0)
    a = v[:0:-1] + v
    b = p[:0:-1] + p
    # exact signed convolution by radix packing
    bits = (
        2 * min(len(a), len(b)) * max(map(abs, a)) * max(map(abs, b)) + 1
    ).bit_length() + 1

    def pack(arr):
        x = 0
        for q in arr:
            x = (x << bits) + q
        return x

    t = pack(a) * pack(b)
    mid = len(v) + len(p) - 2
    # sum |1-vp| and (vp^2)_0
    h = 0
    u = 0
    mask = (1 << bits) - 1
    half = 1 << (bits - 1)
    for i in range(mid + 1):
        s = ((t + half) & mask) - half
        t = (t - s) >> bits
        j = mid - i
        h += 2 * abs(s) if j else abs(B * B - s)
        if j < len(p):
            u += (2 if j else 1) * s * p[j]
    need(h < B * B and B * (2 * p[0] * B * B - u) + h * h <= B**4)


def posdef(A):
    """Use the lower triangle. Round each Schur complement down in PSD order.
    Flooring a quotient increases an entry by less than one. Subtracting
    n on the diagonal dominates all these symmetric errors at once.
    """
    n = len(A)
    for k in range(n):
        x = A[k]
        d = x[k]
        need(d > 0)
        for i in range(k + 1, n):
            y = A[i]
            v = y[k]
            for j in range(k + 1, i + 1):
                y[j] -= (v * A[j][k]) // d
            y[i] -= n


def verify(c):
    """Check all dyadic endpoint data and return the action in units of 32/pi."""

    def integers(x):
        if type(x) is list:
            for entry in x:
                integers(entry)
        else:
            need(type(x) is int)

    for key in ["B", "r", "h", "ts", "f", "poly"]:
        integers(c[key])
    B = c["B"]
    r = c["r"]
    f = c["f"]
    h = c["h"]
    ts = c["ts"]
    n = len(r) - 1
    L = len(ts)
    J = range(L)
    need(
        L >= 2
        and n >= 1
        and B > 0
        and r[0] == 0
        and r[-1] == B
        and len(f) == 2 * n
        and len(h) == n + 1
        and len(c["poly"]) == 2 * n
    )
    need(all(len(row) == L - 1 for row in h) and ts[0] == 0)
    value = sum(
        (
            Rat(h[-1][j - 1], (2 * j + 1) * B) + Rat(ts[j], 2 * (2 * j + 1) ** 3 * B)
            for j in range(1, L)
        ),
        Rat(0),
    )
    for i, (v, p) in enumerate(c["poly"]):
        k = i // 2
        z = k + i % 2
        d = r[k + 1] - r[k]
        need(d > 0)
        poly(v, p, B)
        v = v + [0] * (2 * L)
        C = [[v[abs(a - b)] + v[a + b + 1] for a in J] for b in J]
        S = [[v[abs(a - b)] - v[a + b + 1] for a in J] for b in J]
        U = [f[i] * d] + [
            h[z][j] * d + r[z] * (h[k + 1][j] - h[k][j]) for j in range(L - 1)
        ]
        V = [0] + [(2 * j + 1) * h[z][j - 1] * d for j in range(1, L)]
        # Rows of S T^t before multiplying by C. The full lower-left
        # block represents S T^t C with denominator d*B^3.
        CT = [
            [sum(x * y for x, y in zip(row, U))]
            + [row[0] * V[j] + row[j] * ts[j] * d for j in range(1, L)]
            for row in S
        ]
        F = d * B**2
        A = [[x * F for x in row] for row in C]
        for a, b in zip(CT, S):
            A.append(
                [sum(x * y for x, y in zip(a, row)) for row in C] + [x * F for x in b]
            )
        posdef(A)
        value += Rat(f[i] * d * (r[k] + r[k + 1] + r[z]), 6 * B**3)
    need(value > 0)
    return value


class I:
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        need(self.lo <= self.hi)

    def __add__(self, y):
        return (
            I(self.lo + y.lo, self.hi + y.hi)
            if isinstance(y, I)
            else I(self.lo + y, self.hi + y)
        )

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        if not isinstance(y, I):
            y = I(y)
        z = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(z), max(z))

    __rmul__ = __mul__

    def inv(self):
        need(self.lo > 0)
        return I(1 / self.hi, 1 / self.lo)


def pi_bounds():
    # Machin's identity with alternating series
    def atan(k):
        s = sum(Q((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(18))
        return I(s, s + Q(1, 37 * k**37))

    return 16 * atan(5) - 4 * atan(239)


def coefficients(L, pi):
    # z=1/10. Expand arcsin(rho cos t), rho^2=99/100.
    K = 1 << 110
    N = 4096
    a = K // 2
    u = [0] * L
    for m in range(N):
        b = a
        for l in range(min(m + 1, L)):
            u[l] += b
            b = b * (m - l) // (m + 2 + l)
        a = a * 99 * (2 * m + 1) ** 2 // (400 * (m + 1) * (m + 2))
    root = isqrt(99 * K * K // 100)
    rho = I(Q(root, K), Q(root + 1, K))
    err = Q(2 * N * N, K) + 100 * Q(99, 100) ** N
    return [pi * rho * I(Q(t, K), Q(t, K) + err) * Q(1, 2) for t in u]


def losses(c):
    B = c["B"]
    pi = pi_bounds()
    L = len(c["ts"])
    n = len(c["r"]) - 1
    w = coefficients(L, pi)

    def action(y):
        x = y[0]
        v = I(Q(0))
        for k in range(n):
            a, b = (Q(t, B) for t in c["r"][k : k + 2])
            if x.hi <= a:
                break
            need(x.lo >= a)
            if x.lo >= b:
                step = I(b - a)
            else:
                need(x.hi <= b)
                step = x - a
            u, z = (Q(t, B) for t in c["f"][2 * k : 2 * k + 2])
            v += step * (
                u * (a + step * Q(1, 2))
                + step * ((z - u) / (b - a)) * (a / 2 + step * Q(1, 3))
            )
            if x.hi <= b:
                break
        for i in range(1, L):
            j = 2 * i + 1
            l, r = (Q(row[i - 1], B) for row in c["h"][k : k + 2])
            h = l + (x - a) * ((r - l) / (b - a))
            v += j * y[i] * (x * h + y[i] * Q(c["ts"][i], 2 * B))
        return 32 * v * pi.inv()

    full = action([I(Q(1, (2 * i + 1) ** 2)) for i in range(L)])
    strip = 2 * pi * Q(1, 10) - full + action(w)
    gap = 2 * pi - full
    return full, w[0], gap, strip, strip * gap.inv()


def report(file):
    with gzip.open(file, "rt") as stream:
        c = json.load(stream)
    q = verify(c)
    result = 32 * q / pi_bounds().hi
    print("Verified", len(c["poly"]), "endpoint matrices of order", 2 * len(c["ts"]))
    print("Strict area lower bound in units of 1e-12", result * 10**12 // 1)
    labels = [
        "action",
        "r at z=1/10",
        "hemisphere gap",
        "strip loss",
        "fraction of gap",
    ]
    diag = losses(c)
    need(diag[0].lo <= result <= diag[0].hi)
    for label, x in zip(labels, diag):
        print(
            label,
            int(x.lo * 10**10 // 1),
            int(-(-x.hi * 10**10 // 1)),
            "in units of 1e-10",
        )
    return result


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("pass one or more certificate paths")
    for name in sys.argv[1:]:
        report(name)
