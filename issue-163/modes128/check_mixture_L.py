"""Exact increment from the published profile72 data and radial bound.

Run with Python 3.10+ and the standard library.
    python3 -B check_mixture.py profile72.json.gz [workers]
The referenced profile72 and radial results are inputs to this check.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import gzip
import json
import sys

DATA = "ecd0e6dd1c44c87de3913798cef0f096da113a396b6b74cde363511f833f644f"
STEPS = 8
GRID = 2*STEPS**2
KNOTS = [j*j for j in range(STEPS)] + [GRID-j*j for j in range(STEPS, -1, -1)]


def check(ok):
    if not ok:
        raise ValueError("certificate check failed")


def eliminate(A, count, upper=False):
    """Rounded Schur bound on trailing block. Only lower triangle is used."""
    n = len(A)
    shift = n if upper else -n
    for k in range(count):
        d = A[k][k]
        if d <= 0:
            return False
        for i in range(k+1, n):
            row = A[i]
            v = row[k]
            if v:
                for j in range(k+1, i+1):
                    row[j] -= v*A[j][k] // d
            row[i] += shift
    return True


def cap_shift(profile, L):
    """Certify (N - lo) I - P positive semidefinite in original integer units."""
    if not profile:
        return 0
    cap, *w = profile
    lo, hi = 0, cap-w[0]
    # Zero shift follows already from the published certificate.
    while hi-lo > 2**18:
        mid = (lo+hi)//2
        A = [[-w[i-j] for j in range(i)] + [cap-w[0]-mid]
             for i in range(L)]
        if eliminate(A, L):
            lo = mid
        else:
            hi = mid
    return lo


def inverse_lower(v, sign, scale, B, L):
    """Lower bound for scale times the inverse cosine or sine Gram matrix."""
    J = range(L)
    v = v + [0]*(2*L)
    A = [[(v[abs(i-j)] + sign*v[i+j+1])*(scale//B)
          for j in J] for i in J]
    A += [[scale*int(i == j) for j in J] + [0]*L for i in J]
    check(eliminate(A, L, upper=True))
    return [[-A[L+max(i,j)][L+min(i,j)] for j in J] for i in J]


def endpoint(r0, r1, h0, h1, ts, index, profile, low, v, B, L):
    """Lower bound for the scaled inverse-form matrix at the high test."""
    d = r1-r0
    scale = L*d*B
    beta = [0]*L
    width = 0
    if profile:
        cap, *w = profile
        w.append(0)
        beta = [(L-j)*w[j]-(L-j-1)*w[j+1] for j in range(L)]
        width = ((B-r0)*cap+r0-1)//r0
    T = [[0]*L for i in range(L)]
    T[0][0] = L*d*(low+width)
    r, h = (r0,h0) if index == 0 else (r1,h1)
    for j in range(1, L):
        T[j][j] = L*d*ts[j]
        T[j][0] = L*d*(2*j+1)*h[j-1]
        T[0][j] = L*(d*h[j-1]+r*(h1[j-1]-h0[j-1]))+d*beta[j]
    C = inverse_lower(v, 1, scale, B, L)
    S = inverse_lower(v, -1, scale, B, L)
    M = [C[i] + [-x for x in T[i]] for i in range(L)]
    M += [[-T[j][i] for j in range(L)] + S[i] for i in range(L)]
    # Move the two coordinates of the adjustable entry to the last places.
    order = [*range(1,L), *range(L+1,2*L), 0, L]
    return [[M[i][j] for j in order[:k+1]] for k,i in enumerate(order)]


def gain(A, B1, u, L):
    """Largest integral increase allowed by the lower Schur estimate."""
    if u == 0 or u == GRID:
        return 0
    M = [[(GRID-u)*x+u*y for x,y in zip(a,b)] for a,b in zip(A,B1)]
    check(eliminate(M, 2*L-2))
    a, b, c = M[-2][-1], M[-1][-2], M[-1][-1]
    check(a > 0 and c > 0 and a*c >= b*b)
    return b+isqrt(a*c)


def interval(args):
    r0, r1, h0, h1, ts, end, B, L = args
    d = r1-r0
    A, B1 = [endpoint(r0,r1,h0,h1,ts,i,*end[i],B,L) for i in range(2)]
    y = [gain(A,B1,u,L) for u in KNOTS]
    x = [GRID*r0+u*d for u in KNOTS]
    # The radius denominator is GRID*B and the gain denominator GRID*L*d*B.
    q = sum((b-a)*((2*a+b)*s + (a+2*b)*t)
            for a,b,s,t in zip(x,x[1:],y,y[1:]))
    angular = Q(q, 6*(GRID*B)**3*L*d)
    lo, hi = [cap_shift(e[0],L) for e in end]
    profile = Q(d*((3*B-2*r0-r1)*lo + (3*B-r0-2*r1)*hi), 6*B**3)
    return angular, profile


def verify(path, workers=1, B=2**50, L=76):
    with gzip.open(path, "rb") as src:
        raw = src.read()
    check(sha256(raw).hexdigest() == DATA)
    data = json.loads(raw)
    check(data["B"] == B and len(data["ts"]) == L)
    r,h = data["r"],data["h"]
    positions = list(zip(data["profile"],data["f"],[pair[-1][0]
                          for pair in data["poly"]]))
    work = [(r[k],r[k+1],h[k],h[k+1],data["ts"],positions[2*k:2*k+2],B,L)
            for k in range(len(r)-1)]
    if workers == 1:
        result = list(map(interval, work))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            result = list(pool.map(interval, work))
    angular, profile = [sum(column) for column in zip(*result)]
    old = Q(608127433516997210, 10**18)
    pi_upper = Q(3141592653589793239, 10**18)
    q = old + angular + profile
    bound = 32*q/pi_upper
    print("Intervals", len(work), "interior tests", len(work)*(len(KNOTS)-2))
    print("Angular increment floor in units of 10^-18", int(10**18*angular))
    print("Profile increment floor in units of 10^-18", int(10**18*profile))
    print("Combined action floor in units of 10^-18", int(10**18*q))
    print("Strict area bound in units of 10^-12", int(10**12*bound))
    return bound


if __name__ == "__main__":
    verify(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 1)
