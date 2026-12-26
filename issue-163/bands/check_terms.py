"""Positive combinations of finitely many test rows. Requires python-flint 0.9.0."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from flint import arb, arb_poly, arb_mat, ctx
import json

ctx.prec = 256
M, N = 64, 10

def require(test):
    if not test:
        raise ArithmeticError("positive combination check failed")

def ball(x):
    return arb(x.numerator)/x.denominator

@lru_cache(None)
def circle(k,r):
    h = max(k,r)
    a = ball(min(k,r)/h)
    b = ball(k*r)
    require(a<1)
    L = 64
    while 4*a**(2*L)/(1-a*a) > arb(1)/10**20:
        L *= 2
    def root(z):
        f = [arb(1)]
        for j in range(1,L+N):
            f.append(f[-1]*z*(2*j-3)/(2*j))
        return arb_poly(f)
    f = (root(a)*root(b)).coeffs()
    f += [arb(0)]*(L+N-len(f))
    prod = arb_poly(f[:L][::-1])*arb_poly(f[:L+N])
    tail = 4*a**(2*L)/(1-a*a)
    return [ball(h)*(prod[L-1+j]+arb(0,tail)) for j in range(N)]

def row(k0,v,radii):
    k = ball(k0)
    f,g = v[:N],v[N:]
    q = 1-k*k
    A = arb(2)/9
    def dot(w,z):
        return sum(a*b for a,b in zip(w,z))
    p = [q*k**i for i in range(N)]
    base = q*(dot(f,f)+dot(g,g))-4*dot(f,p)*dot(g,p)/A+2*dot(g,p)**2/A**2
    vals = []
    for r in radii:
        e = circle(k0,r)
        vals.append(sum((f[i]*f[j]-g[i]*g[j])*ball(r)**(i+j)*e[abs(i-j)]
                        for i in range(N) for j in range(N)))
    beta,co = [arb(2)/3],[arb(1)]
    for i in range(M+N+2):
        beta.append(beta[-1]*(2*i+2)/(2*i+5))
    for j in range(1,M):
        co.append(co[-1]*k*k*(2*j-3)/(2*j))
    B = [dot(co,beta[i:])+arb(0,beta[i]*k**(2*M)/q) for i in range(N+2)]
    for d in range(3):
        u = [k**i*B[i+d] for i in range(N)]
        vals.append(k**(2*d+3)*(dot(u,f)**2-dot(u,g)**2))
    return base,[arb(1)]+vals

def verify(name,radii):
    data = json.loads(Path(__file__).with_name(name+'.json').read_text())
    m = len(radii)+4
    require(len(data)==m)
    rows = []
    for j,v in data:
        require(type(j)==int and 0<j<=16416 and len(v)==2*N and all(type(x)==int for x in v))
        rows.append(row(F(j,32000),[arb(x)/10**7 for x in v],radii))
    G = arb_mat([r for _,r in rows]).transpose()
    y = G.solve(arb_mat(m,1,[1]+[0]*(m-1)))
    require(all(y[i,0]>0 for i in range(m)))
    c = sum(y[i,0]*rows[i][0] for i in range(m))
    require(c < -arb(1)/100)
    print(name,m,"positive weights, upper bound on constant",float(c.upper()))

if __name__=="__main__":
    verify("old",[F(1,2),F(5,8)])
    verify("new",[F(17,33),F(31,50),F(17,25)])
