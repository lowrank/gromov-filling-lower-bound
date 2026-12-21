"""Alternative audit via an interval inverse. Requires NumPy and python-flint.
Run after checking the original profile and radius papers.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from flint import arb_mat, arb, ctx, fmpz_mat


def require(ok):
    if not ok:
        raise ValueError("audit failed")


def cap_improvement(profile):
    if not profile:
        return 0
    c, *w = profile
    n = len(w)
    a = [[c*(i == j)-w[abs(i-j)] for i in range(n)] for j in range(n)]
    u = np.array(a, dtype=float)
    shift = max(0, int(np.linalg.eigvalsh(u)[0])-2**13)
    if not shift:
        return 0
    # Floating point specifies a candidate and a congruence. Only exact
    # strict diagonal dominance certifies the shift.
    for i in range(n):
        a[i][i] -= shift
    m = np.array(a, dtype=float)
    k = np.rint(np.linalg.inv(np.linalg.cholesky(m))*2.0**49)
    v = fmpz_mat([[int(x) for x in row] for row in k])
    h = (v * fmpz_mat(a) * v.transpose()).tolist()
    require(all(2*row[i] > sum(map(abs, row)) for i,row in enumerate(h)))
    return shift


def endpoint(data, i):
    b, length = data["B"], len(data["ts"])
    inds = range(length)
    z = data["poly"][i][-1][0]+[0]*(2*length)
    c, s = [[[z[abs(j-l)]+sign*z[j+l+1] for j in inds] for l in inds]
            for sign in [1,-1]]
    r = [F(x,b) for x in data["r"]]
    k = i//2
    side = k+i%2
    x = data["profile"][i] or [0]*(length+1)
    beta = [F((length-j)*a,length*b) for j,a in enumerate(x[1:])]+[0]
    def h(z,j):
        return F(data["h"][z][j-1],b)
    t = [[F(0) for j in inds] for l in inds]
    headroom = -((r[k]-1)*x[0]//r[k]) if x[0] else 0
    t[0][0] = F(data["f"][i]+headroom,b)
    for j in range(1,length):
        t[0][j] = (h(side,j)+r[side]*(h(k+1,j)-h(k,j))/(r[k+1]-r[k])
                   +beta[j]-beta[j+1])
        t[j][0] = (2*j+1)*h(side,j)
        t[j][j] = F(data["ts"][j],b)
    t = [[-arb(x.numerator)/x.denominator for x in row] for row in t]
    mc = (arb_mat(c).inv()*b).tolist()
    ms = (arb_mat(s).inv()*b).tolist()
    mat = arb_mat([mc[j]+t[j] for j in inds] +
                  [[row[j] for row in t]+ms[j] for j in inds])
    return mat, F(cap_improvement(data["profile"][i]),b)


def cell(k):
    ctx.prec = 140
    data = DATA
    l = len(data["ts"])
    m0, c0 = endpoint(data,2*k)
    m1, c1 = endpoint(data,2*k+1)
    x0,x1 = [F(x,data["B"]) for x in data["r"][k:k+2]]
    uvals = [F(j*j,128) for j in range(9)]
    uvals += [1-u for u in reversed(uvals[:-1])]
    rhs = arb_mat(2*l,2)
    rhs[0,0] = rhs[l,1] = 1
    knots = []
    for u in uvals:
        if u in (0,1):
            g = F(0)
        else:
            m = (m0*(u.denominator-u.numerator)+m1*u.numerator)/u.denominator
            v = m.solve(rhs)
            value = 1/((v[0,0]*v[l,1]).sqrt()+v[0,1])
            units = 10**16
            candidate = int(float(value)*units)-max(2, int(abs(float(value))*10))
            require(value > arb(candidate)/units and candidate >= 0)
            g = F(candidate,units)
        knots.append((x0+(x1-x0)*u,g,c0+(c1-c0)*u))
    # Simpson integration on each linear segment.
    incr = F(0)
    for left,right in zip(knots,knots[1:]):
        for t,w in [(0,1),(F(1,2),4),(1,1)]:
            r,g,c = [(1-t)*x+t*y for x,y in zip(left,right)]
            incr += (right[0]-left[0])*(r*g+(1-r)*c)*w/6
    return incr


raw = gzip.decompress((Path(__file__).resolve().parents[1] /
                      "profile_fourier/supplement/profile72.json.gz").read_bytes())
require(sha256(raw).hexdigest()=="ecd0e6dd1c44c87de3913798cef0f096da113a396b6b74cde363511f833f644f")
DATA = json.loads(raw)


if __name__ == '__main__':
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 1
    with ProcessPoolExecutor(max_workers=workers) as pool:
        q = F(608127433516997210,10**18)+sum(pool.map(cell,range(len(DATA['r'])-1)))
    lower = 32*q/F(3141592653589793239,10**18)
    print('Independent action floor, scale 10^18', int(q*10**18))
    print('Independent area floor, scale 10^12', int(lower*10**12))
    require(lower>F(6195552004622,10**12))
