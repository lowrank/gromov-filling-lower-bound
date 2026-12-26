"""Floating point replay of a certificate by numerical quadrature.

This is an independent check of the formulas used by check_pole.py, not a proof.
For every position it evaluates the weight V = A + |sin u| E on Gauss-Legendre
panels of (0, pi/2), forms the Gram matrices of cos(ju), sin(ju) and the square
wave directly from their definitions, and computes the largest singular value of
C^{1/2} T S^{1/2}, which must be below one.  It also reports the mean of 1/V and
the area bound.  No closed form for the moments and no integer arithmetic is used.

Usage: audit_pole.py certificate.json.gz [panels] [nodes per panel]
Needs NumPy.
"""
import gzip
import json
import sys
from math import pi

import numpy as np


def clenshaw(c, x):
    """a_0 + 2 sum_k a_k T_k(x) for the one-sided list c = (a_0, a_1, ...)."""
    b1 = np.zeros_like(x)
    b2 = np.zeros_like(x)
    for a in c[:0:-1]:
        b1, b2 = 2*a + 2*x*b1 - b2, b1
    return c[0] + x*b1 - b2


def main():
    path = sys.argv[1]
    panels = int(sys.argv[2]) if len(sys.argv) > 2 else 128
    order = int(sys.argv[3]) if len(sys.argv) > 3 else 96
    with gzip.open(path, "rt") as src:
        d = json.load(src)
    B = d["B"]
    r = np.array(d["r"], dtype=float)/B
    h = np.array(d["h"], dtype=float)/B
    c = np.array(d["c"], dtype=float)/B
    t = np.array(d["ts"], dtype=float)/B
    f = np.array(d["f"], dtype=float)/B
    n, L = len(r) - 1, len(t)
    j = 2*np.arange(L) + 1
    degree = max(len(x) for p in d["poly"] for x in p[:2]) - 1
    # the integrands have frequency at most 2*degree + 4L in u
    need = (2*degree + 4*L)*(pi/2/panels)/2
    print("largest degree %d; phase per half panel %.0f for %d nodes per panel" % (degree, need, order))
    if order < need + 20:
        print("warning: the quadrature may be too coarse")
    xg, wg = np.polynomial.legendre.leggauss(order)
    edges = np.linspace(0, pi/2, panels + 1)
    u = (0.5*(edges[1:] - edges[:-1])[:, None]*xg + 0.5*(edges[1:] + edges[:-1])[:, None]).ravel()
    w = ((edges[1:] - edges[:-1])[:, None]*wg/2).ravel()*(2/pi)      # weights of the mean
    x = np.cos(2*u)
    su = np.sin(u)
    cm = np.cos(np.outer(j, u))
    sm = np.sin(np.outer(j, u))
    worst = (0.0, -1)
    recip = (0.0, -1)
    for i in range(2*n):
        k, side = divmod(i, 2)
        z = k + side
        dr = r[k+1] - r[k]
        va, ve = (np.array(q, dtype=float)/B for q in d["poly"][i][:2])
        V = clenshaw(va, x) + su*clenshaw(ve, x)
        if V.min() <= 0:
            raise ArithmeticError("nonpositive weight at position %d" % i)
        p0 = d["pole"][i]/B
        m = float(w @ (1/V))*(1 - p0) + p0
        if m > recip[0]:
            recip = (m, i)
        v = V/(1 - p0)
        C = 2*(cm*(w*v)) @ cm.T
        S = np.empty((L + 1, L + 1))
        S[:L, :L] = 2*(sm*(w*v)) @ sm.T
        S[:L, L] = S[L, :L] = 2*(sm*(w*v)) @ np.full(len(u), pi/4)
        S[L, L] = pi**2/8*float(w @ v)
        T = np.zeros((L + 1, L + 1))
        T[0, 0] = f[i]
        T[np.arange(1, L), np.arange(1, L)] = t[1:]
        T[0, 1:L] = h[z] + r[z]*(h[k+1] - h[k])/dr
        T[1:L, 0] = j[1:]*h[z]
        T[0, L] = c[z] + r[z]*(c[k+1] - c[k])/dr
        T[L, 0] = c[z]
        Ls = np.linalg.cholesky(S)
        if p0 > 0:
            Ce = np.zeros((L + 1, L + 1))
            Ce[:L, :L] = C
            Ce[L, L] = 1/(2*p0)
            N = np.linalg.cholesky(Ce).T @ T @ Ls
        else:
            if T[L, 0] != 0:
                raise ArithmeticError("pole coefficient without point mass at position %d" % i)
            N = np.linalg.cholesky(C).T @ T[:L] @ Ls
        lam = np.linalg.svd(N, compute_uv=False)[0]
        if lam > worst[0]:
            worst = (lam, i)
    q = (t[1:]/(2*j[1:]**3)).sum() + (h[n]/j[1:]).sum()
    for i in range(2*n):
        k, side = divmod(i, 2)
        q += f[i]*(r[k+1] - r[k])*(r[k] + r[k+1] + r[k+side])/6
    print("positions", 2*n)
    print("largest singular value %.12f at position %d (must be below 1)" % worst)
    print("largest mean of 1/v plus point mass %.12f at position %d (must be at most 1)" % recip)
    print("area bound %.12f" % (32*q/pi + 4*pi*c[n]))


if __name__ == "__main__":
    main()
