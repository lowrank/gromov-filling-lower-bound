"""Verify two upper bounds for modified radial actions with fixed mixed functions.

Python 3.10+ standard library. Arguments are pole160.json.gz and directions.bin.gz.
"""
import gzip
from hashlib import sha256
import json
from math import isqrt
import struct
import sys

N, L, M = 144, 160, 512
HASH = "4e059958f28255d2c479dd45b37fb218a951562437f023470440ca5102e44487"
B = 1 << 50
R = 1 << 60
D = 1 << 160


def check(ok):
    if not ok:
        raise ValueError("failed certificate test")


class I:
    """Integer enclosure [a/D,b/D]."""
    __slots__ = "a", "b"

    def __init__(self, a, b):
        self.a, self.b = a, b

    def __add__(self, y):
        if type(y) is int:
            return I(self.a+y*D, self.b+y*D)
        return I(self.a+y.a, self.b+y.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return y+(-self)

    def __mul__(self, y):
        if type(y) is int:
            return I(self.a*y, self.b*y) if y >= 0 else I(self.b*y, self.a*y)
        v = self.a*y.a, self.a*y.b, self.b*y.a, self.b*y.b
        return I(min(v)//D, -(-max(v)//D))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if type(y) is int:
            check(y > 0)
            return I(self.a//y, -(-self.b//y))
        check(y.a > 0)
        return self*I(D**2//y.b, -(-D**2//y.a))

    def __abs__(self):
        return I(0, max(abs(self.a), abs(self.b)))

    def sqrt(self):
        check(self.a >= 0)
        return I(isqrt(self.a*D), isqrt(self.b*D)+1)


def rat(x, y=1):
    return I(x*D, x*D)/y


def atan(d):
    t = sum(rat((-1)**m, (2*m+1)*d**(2*m+1)) for m in range(18))
    return t+I(0, rat(1, 37*d**37).b)


PI = 16*atan(5)-4*atan(239)


def table():
    """Integer trigonometric tables at scale R with errors <= 1."""
    c = [None]*(M+1)
    c[0], c[M] = rat(1), rat(0)
    step = M//2
    while step:
        for k in range(step, M, 2*step):
            z = c[2*k] if 2*k <= M else -c[2*M-2*k]
            c[k] = ((1+z)/2).sqrt()
        step //= 2
    q = [z.a*R//D for z in c]
    check(all(z.b*R <= (v+1)*D for z, v in zip(c, q)))
    cyc = q+[-x for x in q[-2::-1]]+[-x for x in q[1:]]+q[-2:0:-1]
    check(len(cyc) == 4*M)
    co = [[cyc[(j*k) % (4*M)] for k in range(M)] for j in range(1, 2*M, 2)]
    si = [[cyc[(M-j*k) % (4*M)] for k in range(1, M+1)] for j in range(1, 2*M, 2)]
    return co, si


def moments(angles, trig):
    """Enclose j P_j, j Q_j and Q_sigma of one monotone angular map."""
    co, si = trig
    m = 65535
    check(all(0 <= a <= b <= m for a, b in zip(angles, angles[1:])))
    g = [R*(m*m-x*x)//(m*m+x*x) for x in angles]
    p = [R*(2*m*x)//(m*m+x*x) for x in angles]
    dg = [a-b for a, b in zip(g, g[1:]+[0])]
    dp = [a-b for a, b in zip(p, [0]+p[:-1])]
    check(min(dg+dp) >= 0 and max(sum(dg), sum(dp)) <= R)
    def transform(H, w):
        err = (2*M+1)*R
        out = []
        for row in H:
            u = sum(x*y for x, y in zip(row, w))
            out.append(I((u-err)*(D//(R*R)), (u+err)*(D//(R*R))))
        return out
    A = transform(si, dg)
    C = transform(co, dp)
    sigma = PI*PI*I(sum(p), sum(p)+M)*D/(8*M*R)
    return A, C, sigma


def prove(d, laws):
    check(d["B"] == B and len(d["r"]) == N+1 and len(d["ts"]) == L)
    trig = table()
    h, c, t, r = (d[k] for k in ("h", "c", "ts", "r"))
    K = sum(rat(x, B*j) for j, x in zip(range(3, 2*L, 2), h[-1]))
    K += PI*PI*c[-1]/(8*B)
    beta = [rat(0) for _ in range(M)]
    for k in range(N):
        P, Q, sigma = moments(laws[k], trig)
        u, v = r[k:k+2]
        w = rat(v*v-u*u, 2*B*B)
        x = rat(u+2*v, 3*(u+v))
        slope = (u+x*(v-u))/(v-u)
        ip, iq = rat(1)/P[0], rat(1)/Q[0]
        term = PI*PI*ip*iq/16
        def pair(a, b):
            mid = (a+x*(b-a))/B
            return mid, mid+slope*(b-a)/B
        y, z = pair(c[k], c[k+1])
        term -= z*sigma*iq+y*PI*ip/4
        for a in range(1, L):
            y, z = pair(h[k][a-1], h[k+1][a-1])
            term -= z*Q[a]*iq/(2*a+1)+y*P[a]*ip
        K += w*term
        gamma = w*ip*iq
        for a in range(M):
            beta[a] += gamma*P[a]*Q[a]
    def residual(a):
        j = 2*a+1
        return rat(1, 2*j**3)-beta[a]/(j*j)
    fixed = K+sum(rat(t[a], B)*residual(a) for a in range(1, L))
    free = K+sum(abs(residual(a)) for a in range(1, M))
    free += rat(1, 4*(2*M)**2)+sum(abs(y) for y in beta)*7/(4*M)**2
    return 32*fixed/PI, 32*free/PI


def load_data(name):
    with gzip.open(name) as f:
        content = f.read()
    check(sha256(content).hexdigest() == HASH)
    return json.loads(content)


if __name__ == "__main__":
    with gzip.open(sys.argv[2]) as f:
        raw = f.read()
    check(len(raw) == 2*M*N)
    laws = list(struct.iter_unpack("<%dH" % M, raw))
    fixed, free = prove(load_data(sys.argv[1]), laws)
    for name, value, limit in (("fixed diagonal", fixed, 6224512066),
                               ("free diagonal", free, 6238352403)):
        print(name, "upper bound in 1e-9 units", value.b*10**9//D+1)
        check(value.b*10**9 < limit*D)
    print("verified")
