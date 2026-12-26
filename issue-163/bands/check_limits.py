"""Exact polynomial certificates. Python standard library, no solver."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json

def require(condition, context):
    if not condition:
        raise ArithmeticError(context)

def legs(x, d):
    # Shifted Legendre polynomials and x derivatives.
    p, h = [F(1), 2*x-1], [F(0), F(2)]
    for l in range(1,d):
        p.append(((2*l+1)*p[1]*p[l]-l*p[l-1])/(l+1))
        h.append(((2*l+1)*(2*p[l]+p[1]*h[l])-l*h[l-1])/(l+1))
    return p, h

def bernstein(d):
    # Inverse of evaluation at j/d, by exact row reduction.
    a = []
    for j in range(d+1):
        x = F(j,d)
        a.append([comb(d,l)*x**l*(1-x)**(d-l) for l in range(d+1)]
                 + [F(i==j) for i in range(d+1)])
    for j in range(d+1):
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(d+1):
            if i != j:
                a[i] = [v-a[i][j]*w for v,w in zip(a[i],a[j])]
    return [row[d+1:] for row in a]

def edges(n, mode):
    for i,j in combinations_with_replacement(range(n),2):
        if i==j and i in (0,n-1):
            continue
        if mode=='jet' and (i,j)==(0,n-1):
            continue
        yield i,j,False
        if 0<i<j<n-1:
            yield i,j,True

def verify(name,K,n,d,mode):
    data = json.loads(Path(__file__).with_name(name+'.json').read_text())
    Y,G = data['Y'],data['G']
    A = F(2,9)
    blocks = {'hardy':[n,n-1], 'pair':[n,2*n], 'jet':[n-1]*3}[mode]
    eq = list(edges(n,mode))
    require(len(Y)==d-1 and all(len(row)==len(eq) for row in Y), 'Y')
    require(len(G)==3*len(blocks),'G')
    require(all(type(z)==int for row in Y for z in row),'integer Y')
    require(all(type(z)==int for g in G for a in g for z in a),'integer G')
    if mode!='pair':
        # These imply endpoint cancellations identically in the outer radius.
        require(all(a[0]==0 for a in G[0]), 'endpoint vectors')
        for e,(i,j,angular) in enumerate(eq):
            if i==0:
                require(sum(row[e] for row in Y)==0, 'radial trace')
        for a in G[len(blocks)]:
            for sign in (1,-1):
                require(sum(z*sign**l for l,z in enumerate(a[::blocks[0]]))==0,
                        'polynomial trace')
    pairs = list(combinations_with_replacement(range(n),2))
    def evaluate(x, endpoint=False):
        p,h = legs(x,d)
        k = K*x
        row = {ij:F(0) for ij in pairs}
        c = F(0)
        def add(i,j,v):
            row[min(i,j),max(i,j)] += v
        def square(v, w, shift=0, diagonal=False):
            for i,j in combinations_with_replacement(range(len(v)),2):
                if not diagonal or i==j:
                    add(i+shift,j+shift,w*(1 if i==j else 2)*v[i]*v[j])
        for group in ([0] if endpoint else [1,2]):
            w = 4*x*(1-x) if group==2 else F(1)
            r = [1,d//2+1,d//2][group]
            for b,m in enumerate(blocks):
                for a in G[group*len(blocks)+b]:
                    require(len(a)==m*r,'factor size')
                    v = [sum(p[l]*a[l*m+j] for l in range(r)) for j in range(m)]
                    norm = sum(t*t for t in v)
                    if b==0:
                        square(v,w)
                        if mode=='jet':
                            c += w*(2*norm-3*v[0]**2)
                            square([0]+v[1:],-w,1)
                        else:
                            c += w*(norm-2*v[0]**2)
                    elif mode=='pair':
                        square(v[:n],w)
                        square(v[n:],-w)
                        c += w*(norm-4*v[0]*v[n]/A+2*v[n]**2/A**2)
                    else:
                        c += w*norm
                        square(v,-w if b==1 else w,1,mode=='jet')
        for e,(i,j,ang) in enumerate(eq):
            y = sum(p[l]*Y[l][e] for l in range(d-1))
            dy = sum(h[l]*Y[l][e] for l in range(d-1))
            a,b = 2*i+1,2*j+1
            if endpoint:
                if not ang:
                    add(i,j,(1-K**2)*y)
                continue
            if ang:
                add(i,j,2*(j-i)*(1+k*k)*y)
                add(i-1,j,-k*a*y)
                add(i+1,j,-k*a*y)
                add(i,j-1,k*b*y)
                add(i,j+1,k*b*y)
            else:
                add(i,j,((j-i)*(1+k*k)-1+3*k*k)*y-x*(1-k*k)*dy)
                if i==j:
                    add(i,i+1,-k*a*y)
                    add(i-1,i,k*a*y)
                else:
                    add(i+1,j,-k*a*y)
                    add(i,j-1,k*b*y)
        return [c]+[row[ij] for ij in pairs]
    end = evaluate(F(1),True)
    grid = [evaluate(F(j,d)) for j in range(d+1)]
    B = bernstein(d)
    def coefficients(values):
        return [sum(a*b for a,b in zip(row,values)) for row in B]
    constant = end[0]+sum(coefficients([g[0] for g in grid]))/F(d+1)
    error = F(0)
    for i,(a,b) in enumerate(pairs,1):
        q = coefficients([g[i] for g in grid])
        if mode=='pair':
            error += 42*(abs(end[i])+max(map(abs,q)))
        elif a==0:
            require(end[i]==0,'unbounded endpoint')
            if b==0:
                require(q[0]==q[-1]==0,'unbounded entry')
                error += 20*max(abs(q[l])*F(d*(d-1),l*(d-l)) for l in range(1,d))
            else:
                error += 100*max(map(abs,q))
        else:
            error += 2*(abs(end[i])+max(map(abs,q)))
    print(name, 'K =', K, 'constant, error',float(constant/10**24),float(error/10**24))
    cb,eb = {"pair":(-1590,55), "hardy":(-6050,2), "jet":(-12170,3)}[mode]
    require(constant < cb*10**18 and error < eb*10**18,"table")
    require(constant+error < 0,name)

if __name__=='__main__':
    verify("hardy",F(5,9),7,6,"hardy")
    verify("jet",F(4,5),8,8,"jet")
    verify("pair",F(21,40),7,8,"pair")
