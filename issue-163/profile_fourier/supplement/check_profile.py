"""Verify the profile inequalities and the strict area bound with Python 3.10+."""
import gzip
import json
import sys
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ValueError("invalid certificate")


def row(a, n):
    check(len(a) == n and all(type(x) is int for x in a))


def positive(A):
    n = len(A)
    for k in range(n):
        d = A[k][k]
        check(d > 0)
        for i in range(k + 1, n):
            y = A[i]
            x = y[k]
            for j in range(k + 1, i + 1):
                y[j] -= x * A[j][k] // d
            y[i] -= n


def convolution(a, b):
    # Each signed coefficient has absolute value at most M. Add M to
    # every product digit before extracting it in base 256**size.
    M = len(a) * max(map(abs, a)) * max(map(abs, b))
    size = 1 + (2*M).bit_length() // 8

    def encode(x):
        return x.to_bytes(size, "little")

    def pack(x):
        def part(sign):
            digits = b"".join(encode(max(0, sign*t)) for t in x)
            return int.from_bytes(digits, "little")
        return part(1) - part(-1)

    n = len(a) + len(b) - 1
    bias = int.from_bytes(encode(M)*n, "little")
    digits = (pack(a)*pack(b) + bias).to_bytes(size*n, "little")
    return [int.from_bytes(digits[i:i+size], "little") - M
            for i in range(0, n*size, size)]


def weight(v, p, B):
    row(v, len(v))
    row(p, len(p))
    check(v and p and v[0] > 0)
    a, b = v[:0:-1] + v, p[:0:-1] + p
    m = len(v) + len(p) - 2
    w = convolution(a, b)
    e = abs(B**2 - w[m]) + 2*sum(map(abs, w[m+1:]))
    u = sum(x*y for x, y in zip(w[len(v)-1:], b))
    check(e < B**2 and B**4 - e**2 - 2*p[0]*B**3 + B*u >= 0)


def profile(a, r0, L, B):
    if not a:
        return [0]*L, 0, Q(0)
    row(a, L+1)
    cap, w = a[0], a[1:]
    check(r0 > 0 and cap > 0)
    J = range(L)
    positive([[w[abs(i-j)] for i in J] for j in J])
    positive([[cap*(i == j) - w[abs(i-j)] for i in J] for j in J])
    w.append(0)
    b = [(L-j)*w[j] - (L-j-1)*w[j+1] for j in J]
    cost = sum(Q(x, 2*j+1) for j, x in enumerate(b))
    add = (Q(B, r0)*cost - b[0]) / (L*B)
    width = ((B-r0)*cap + r0-1) // r0
    return b, width, add


def matrix(v, p, B, t, d, top, left):
    weight(v, p, B)
    L = len(t)
    J = range(L)
    v = v + [0]*(2*L)
    C = [[v[abs(i-j)] + v[i+j+1] for j in J] for i in J]
    S = [[v[abs(i-j)] - v[i+j+1] for j in J] for i in J]
    scale = L*d*B**2
    A = [[x*scale for x in z] for z in C]
    for z in S:
        tmp = [sum(x*y for x, y in zip(z, top))]
        tmp += [z[0]*left[j] + z[j]*t[j]*L*d for j in range(1, L)]
        A.append([sum(x*y for x, y in zip(tmp, c)) for c in C]
                 + [x*scale for x in z])
    positive(A)


def verify(data):
    B, r, h, t, f, a, polys = (data[k] for k in
                                ("B", "r", "h", "ts", "f", "profile", "poly"))
    n, L = len(r)-1, len(t)
    check(type(B) is int and B > 0 and n > 0 and L > 1)
    row(r, n+1)
    row(t, L)
    row(f, 2*n)
    check(len(h) == n+1 and len(a) == len(polys) == 2*n)
    check(r[0] == t[0] == 0 and r[-1] == B)
    for v in h:
        row(v, L-1)
    q = sum(Q(h[n][j-1], B*(2*j+1)) + Q(t[j], 2*B*(2*j+1)**3)
            for j in range(1, L))
    count = 0
    for i, choices in enumerate(polys):
        k, side = divmod(i, 2)
        z = k+side
        d = r[k+1]-r[k]
        check(d > 0 and len(choices) in (1, 2))
        b, width, add = profile(a[i], r[k], L, B)
        q += (Q(f[i], B) + add)*Q(d*(r[k]+r[k+1]+r[z]), 6*B**2)
        top = [0]
        left = [0]
        for j in range(1, L):
            y = h[z][j-1]
            top.append(L*(d*y+r[z]*(h[k+1][j-1]-h[k][j-1])) + d*b[j])
            left.append(L*d*(2*j+1)*y)
        for side in range(1 + int(width > 0)):
            top[0] = L*d*(f[i]+side*width)
            v, p = choices[min(side, len(choices)-1)]
            matrix(v, p, B, t, d, top, left)
            count += 1
    return q, count, 2*sum(bool(x) for x in a)


def atan_bounds(d):
    x = sum(Q((-1)**m, (2*m+1)*d**(2*m+1)) for m in range(18))
    return x, x + Q(1, 37*d**37)


if __name__ == "__main__":
    with gzip.open(sys.argv[1], "rt") as src:
        q, count, extras = verify(json.load(src))
    pi_upper = 16*atan_bounds(5)[1] - 4*atan_bounds(239)[0]
    m = int(32*q*10**12 // pi_upper)
    check(m > 0 and 32*q*10**12 > m*pi_upper)
    print("Angular matrices", count, "profile matrices", extras)
    print("Floor of 10^18 times the action parameter", int(10**18*q))
    print("Strict area bound in units of 10^-12", m)
    print("verified")
