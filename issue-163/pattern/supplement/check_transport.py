"""Trial ellipse diagnostics. Run from supplement using Python 3.10+."""
import gzip
import json
from math import isqrt
import struct

N, M = 144, 512
B = 1 << 50
R = 1 << 96
D = 1 << 240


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
    co = [[cyc[(j*k) % (4*M)] for k in range(M)] for j in (1,)]
    si = [[cyc[(M-j*k) % (4*M)] for k in range(1, M+1)] for j in (1,)]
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


def arc_cos(z):
    # 2 atan sqrt((1-z)/(1+z)), using two half-angle steps before the series.
    check(0 <= z.a and z.b < D)
    t = ((1-z)/(1+z)).sqrt()
    for _ in range(2):
        t = t/(1+(1+t*t).sqrt())
    check(0 <= t.a and 4*t.b <= D)
    v, y = t, rat(0)
    for n in range(24):
        y += v/(2*n+1)
        v = -v*t*t
    return 8*(y+I(0, (v/49).b))


def primitive(r, c):
    if r.b <= c.a:
        return rat(0)
    check(r.a > c.b)
    return (r*r-c*c).sqrt()-c*arc_cos(c/r)


def read():
    with gzip.open("pole160.json.gz") as f:
        data = json.load(f)
    with gzip.open("directions.bin.gz") as f:
        raw = f.read()
    checks = data["B"] == B and len(data["r"]) == N+1 and len(raw) == 2*N*M
    check(checks and data["r"][0] == 0 and data["r"][-1] == B)
    trig = table()
    for i, v in enumerate(struct.iter_unpack("<%dH" % M, raw)):
        l, r = data["r"][i:i+2]
        P, Q, _ = moments(v, trig)
        check(l < r and min(P[0].a, Q[0].a) > 0)
        yield rat(l, B), rat(r, B), P[0], Q[0]


def loss(rows, p):
    x = rat(0)
    for l, r, P, Q in rows:
        c = Q*p
        x += (primitive(r, c)-primitive(l, c))/P
    return (1-p)*PI/2-x


def output(title, z):
    unit = 10**12
    a = (z.a*unit)//D
    check(a*D < z.a*unit and z.b*unit < (a+1)*D)
    print(title, "in strict bin", a, a+1, "at scale 10^-12")
    return a


def diagnostic(rows):
    length = sum((r-l)/P for l, r, P, Q in rows)
    area = PI*sum((r*r-l*l)/(P*Q) for l, r, P, Q in rows)
    check(output("length", length) == 1548398984583)
    check(output("area", area) == 6049380562535)
    for n in (0, 30000, 50000, 70000, 80000, 80718, 90000, 95000, 99000, 100000):
        z = loss(rows, rat(n, 100000))
        output("D at %d/100000" % n, z)
        if n == 80718:
            k = rat(1)/(1-2*z/PI)
            output("necessary dilation", k)
            check(k.a*100000 > 102854*D)


def positive(z):
    return I(max(z.a, 0), max(z.b, 0))


def safe_primitive(r, c):
    if r.b <= c.a:
        return rat(0)
    z = c/r
    if z.b >= D:
        # The increasing radial integrand is at most one.
        return positive(r-c)*I(0, D)
    return positive(r*r-c*c).sqrt()-c*arc_cos(z)


def tail(rows, index, p):
    y = rat(0)
    for j in range(index, len(rows)):
        l, r, P, Q = rows[j]
        c = Q*p
        y += safe_primitive(r, c)/P
        if j > index:
            y -= safe_primitive(l, c)/P
    return p+2*y/PI


def threshold(rows):
    starts = [l/Q for l, r, P, Q in rows]
    i = 61
    q = starts[i]
    obs = tail(rows, i, q)
    check(all(z.a > q.b for z in starts[i+1:]))
    check(output("witness threshold", q) == 810882941489)
    output("witness lower dilation", rat(1)/obs)
    output("witness cut", rows[i][0])
    check(rows[i][0].a == rows[i][0].b == (825833606374865*D)//B)
    check(output("required excess", PI*(1-obs)) == 87462753206)
    lower, upper = 1028637535422, 1028637535423
    check(obs.b*lower < D*10**12 and obs.a*upper > D*10**12 and obs.b < D)
    # First tail term is convex and the later terms are concave.
    count = 0

    def prove(j, l, h, left, right, depth):
        nonlocal count
        check(depth < 48 and right.a > obs.b)
        check((l is q and j == i) or left.a > obs.b)
        count += 1
        x, r, P, Q = rows[j]
        u = l*Q/r
        delta = safe_primitive(r, h*Q)-safe_primitive(r, l*Q)
        if u.b >= D:
            check(u.a >= D)
            error = rat(0)
        else:
            error = 2*(delta+Q*arc_cos(u)*(h-l))/(P*PI)
        if (right-error).a > obs.b:
            return
        t = (l+h)/2
        mid = tail(rows, j, t)
        prove(j, l, t, left, mid, depth+1)
        prove(j, t, h, mid, right, depth+1)

    end = rows[-1][1]/rows[-1][3]
    check(end.a > D)
    for j in range(N-1, -1, -1):
        p = starts[j]
        if p.a >= end.b:
            continue
        check(p.b < end.a)
        prove(j, p, end, tail(rows, j, p), tail(rows, j, end), 0)
        end = p
    check(end.a == end.b == 0)
    print("Uniform dilation verified in bin", lower, upper, "tests", count)


if __name__ == "__main__":
    rows = list(read())
    diagnostic(rows)
    threshold(rows)
