"""Check all triangular layers with rational intervals and no dependencies."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json
if not __debug__:
    raise SystemExit('Run without optimization flags.')

class I:
    def __init__(self, lo, hi=None):
        self.l = F(lo)
        self.h = F(hi if hi is not None else lo)
        assert self.l <= self.h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, b):
        if not isinstance(b, I):
            b = I(b)
        return I(self.l + b.l, self.h + b.h)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, I):
            b = I(b)
        p = [a * c for a in (self.l, self.h) for c in (b.l,b.h)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if not isinstance(b, I):
            b = I(b)
        assert b.l > 0
        return self * I(1/b.h, 1/b.l)

def sc(x, parity):
    y = x if parity else I(1)
    ans = I(0)
    for n in range(parity, 36, 2):
        ans += y * F((-1)**(n//2), factorial(n))
        y = y*x*x
    rem = x.h**36 / factorial(36)
    return ans + I(-rem,rem)

def sin(x):
    return sc(x,1)

def cos(x):
    return sc(x,0)

def atan(q):
    v = sum(F((-1)**n, (2*n+1)*q**(2*n+1)) for n in range(14))
    return I(v, v+F(1,29*q**29))

machin = 16*atan(5)-4*atan(239)
pi = I('3.14159265358','3.14159265360')
assert pi.l < machin.l <= machin.h < pi.h

rows = {}
for m,k,*data in json.loads(Path(__file__).with_name('layers.json').read_text()):
    key = int(m),int(k)
    assert key not in rows
    rows[key] = list(map(F,data))

for m,limit in [(9,6871),(11,6831),(13,6806),(15,6790)]:
    h = pi/m
    s,c = sin(h),cos(h)
    total = I(1)/(s*c)
    M = [I(j+1)+(-1)**(j+1)*sin((j+1)*h)/s for j in range(m-2)]
    V = [I(j+1)+(-1)**(j+1)*sin(j*h)/(s*c) for j in range(m-2)]
    M[0],V[0] = I(0),I(1)
    mx = F(0)
    for k in range((m-3)//2,0,-1):
        *entries,beta,J = rows.pop((m,k))
        assert len(entries) == k-1 and J>0
        p = [F(0),F(m)] if k==1 else [F(0),entries[0],F(0)] + entries[1:]
        p += [m-a for a in reversed(p[1:])]
        assert len(p) == len(M) == len(V) == 2*k+1
        assert p[2] == 0
        ext = lambda j: p[j%len(p)] + m*(j//len(p))
        assert all(ext(j+1)>=ext(j-1) for j in range(len(p)))
        assert M[0].h == M[0].l == 0 and V[0].l == V[0].h == 1
        for j in range(1,len(p)):
            w = p[j]-M[j]
            x,y = V[j]-M[j]-beta*w, w/J
            mx = max(mx,(x*x+y*y).h)
        total += J
        M = [I(0)] + [a-1 for a in V[3:]]
        V = [I(a+1) for a in p[:-2]]
    area = pi*pi*total/m
    assert mx < F(9999,10000)
    assert area.h < F(limit,1000)
    print(m, float(mx), float(area.h), 'verified <',limit,'/ 1000')
assert not rows
