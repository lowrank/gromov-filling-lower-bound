#!/usr/bin/env python3
"""Exact checks for Weights on shortest loops and a four-loop test.

Python 3.10+ and SymPy 1.13.3.  Run without -O.  The code checks the
displayed algebra and constants, not the geometric or measure arguments.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import product, combinations
import sympy as sy

if not __debug__:
    raise RuntimeError("Run this checker without -O")


def root_bounds(x):
    """Round a nonnegative rational down and strictly up in units of 1e-8."""
    x = F(x)
    k = isqrt(10**16 * x.numerator // x.denominator)
    a, b = F(k, 10**8), F(k + 1, 10**8)
    assert a*a <= x < b*b
    return a, b


def psi(x):
    return root_bounds(2*x*x if x <= F(1, 2) else x/(2*(1-x)))


def atan_bounds(n):
    terms = [F((-1)**i, (2*i+1) * n**(2*i+1)) for i in range(10)]
    return sum(terms), sum(terms[:-1])


# Machin's formula with alternating remainders
a5, b5 = atan_bounds(5)
a239, b239 = atan_bounds(239)
pi_lo = 16*a5 - 4*b239
pi_hi = 16*b5 - 4*a239
assert F('3.14159') < pi_lo < pi_hi < F('3.14160')
sq_lo, sq_hi = root_bounds(2)
beta_lo = 2 - F(9, 10)/sq_lo
beta_hi = 2 - F(9, 10)/sq_hi
assert F('1.363') < beta_lo < beta_hi < F('1.364')


def check_algebra():
    z, t, u, A, D, S = sy.symbols('z t u A D S')
    gap = lambda v: v*(v-t) - z*z*(1-t)**2
    assert sy.expand(gap(z)-z*t*(2*z-1)+z*z*t*t) == 0
    assert sy.cancel(gap(4*z*z/(1+4*z*z)) +
                     z*z*(t-1+2/(1+4*z*z))**2) == 0
    # Rational circle parametrization for each of the two directions.
    # Reduce the bivariate identity by clearing denominators.
    m, n = sy.symbols('m n')
    ca, sa = (1-m*m)/(1+m*m), 2*m/(1+m*m)
    cb, sb = (1-n*n)/(1+n*n), 2*n/(1+n*n)
    ca2, cb2 = ca**2-sa**2, cb**2-sb**2
    dot, sine, add = ca*cb+sa*sb, ca*sb-sa*cb, ca*cb-sa*sb
    h, ell = sy.Rational(1, 2), sy.Rational(1, 6)
    X = sine*ca + dot*sa*(h+ell*ca2)
    Y = sine*cb - dot*sb*(h+ell*cb2)
    Q = sa**2*ca2**2 + sb**2*cb2**2
    base = h*h+(ell-h*h)*A*D + ell*S**2 - ell*(1+2*S**2)*A**2
    f = base.subs({A: add, D: dot, S: sine}) + ell*ell*Q
    assert sy.expand(sy.together(X**2+Y**2-sine**2-dot**2*f)
                     .as_numer_denom()[0]) == 0
    assert sy.cancel(1-add*dot-sa**2-sb**2) == 0
    # Complete the square after Q <= 1-AD.
    v = 1+2*S**2
    upper = sy.Rational(5, 18)+S**2/6+D**2/(54*v)
    assert sy.cancel(upper-(base+ell**2*(1-A*D))
                     -v*(A+D/(3*v))**2/6) == 0
    assert sy.cancel(upper.subs({D**2: 1-S**2})*v
                     - v*(8+4*S**2)/27 + S**2*(1-S**2)/27) == 0
    numerator = (1-S)*(67+5413*S-1600*S**2-1600*S**3)
    assert sy.expand(((11+9*S)/20)**2-S**2-(1-S**2)*(8+4*S**2)/27
                     -numerator/10800) == 0
    assert 5413 > 2*1600
    g = sy.sqrt(u/(2*(1-u)))
    assert sy.simplify(sy.diff(g,u,2)/g-(4*u-1)/(4*u*u*(1-u)**2)) == 0
    assert sy.simplify(sy.diff(g,u).subs(u,h)-sy.sqrt(2)) == 0
    print('OK  tube roots, angular polynomial and convexity')


def check_lower():
    x = [F(i, 1000) for i in (0,14,33,57,85,119,158,203,255,
                               314,380,455,532,601,668,732,795)]
    w = (1000,680,486,358,268,203,155,118,90,68,50,37,27,19,12,6)
    p = [b-a for a,b in zip(x,x[1:])]
    assert len(w) == len(p) == 16 and min(p) > 0
    I = sum(a*b for a,b in zip(p,w))
    B = sum(a*b*(u+v-root_bounds(u*u+v*v)[1])
            for a,u in zip(p,w) for b,v in zip(p,w))
    T = sum(a*u*(psi(x[i])[1]+psi(x[i+1])[1])/2
            for i,(a,u) in enumerate(zip(p,w)))
    assert B/I > F('0.23606') and T/I < F('0.21637')
    assert (B-T)/I > F('0.01969') > beta_hi/70
    assert 71*pi_lo*pi_lo/140 > F('5.00529')
    print('OK  16 weights, B/I > 0.23606, T/I < 0.21637, C > 71 pi^2/140')


def check_ceiling():
    h = (1000000,992975,972598,940768,900132,853540,803618,752524,
         701874,652785,605963,561805,520488,482043,446404,413449,
         383024,354960,329085,305230,283233,262942,244216,226924,
         210944,196167,182493,169828,158090,147202,137095,127706,
         118977,110855,103293,96247,89677,83545,77821,72472,
         67470,62789,58407,54302,50453,46843,43454,40271,
         37280,34405,31583,28807,26075,23380,20720,18089,
         15486,12908,10357,7844,5387,3040,969,1)
    assert len(h) == 64 and min(h) > 0
    z = [F(89,100)*F(i,64)**2 for i in range(65)]
    p = [b-a for a,b in zip(z,z[1:])]
    for m,u in enumerate(h):
        # Round each square root in the denominator up.
        row = sum(a*(1-u/root_bounds(u*u+v*v)[1]) for a,v in zip(p,h))
        assert 2*row-psi(z[m])[0] < F('0.031')
    assert 2*z[-1]+(2-sq_lo)*(1-z[-1])-psi(z[-1])[0] < 0
    assert pi_hi**2/2 * (1+F('0.031')/beta_lo) < F('5.05')
    print('OK  64 rows and tail, scalar family has ceiling below 5.05')


def unsigned_four(squared_sines):
    """Return a Gram realization or None for six exact rational entries.

    Order 12,13,14,23,24,34. One matrix realizes a single quadruple.
    """
    if len(squared_sines) != 6:
        raise ValueError("Supply all six squared sines")
    v = [sy.Rational(x) for x in squared_sines]
    if not all(0 <= x <= 1 for x in v):
        raise ValueError("Expected squared sines in [0,1]")
    pairs = list(combinations(range(4), 2))
    for signs in product([-1, 1], repeat=3):
        M = sy.eye(4)
        for (i, j), x, sign in zip(pairs, v, (1, 1, 1) + signs):
            M[i,j] = M[j,i] = sign*sy.sqrt(1-x)
        if sy.simplify(M.det()) != 0:
            continue
        if all(sy.simplify(M.extract(I, I).det()) >= 0
               for I in combinations(range(4), 3)):
            return M
    return None


def check_four():
    d, q, r, p = sy.symbols('d q r p')
    assert sy.expand((sy.Matrix([[q, q+d],[q+d,q]]).det()
                      + d*(2*q+d))) == 0
    assert sy.expand(((1-r)*sy.eye(4)+r*sy.ones(4)).det()
                     - (1-r)**3*(1+3*r)) == 0
    assert sy.expand((1-p)**2-2*((1-2*p)/3+p**2)
                     -(1-2*p-3*p**2)/3) == 0
    assert sy.expand((sy.Rational(1,3)-p)**2+sy.Rational(2,9)
                     -(1-2*p)/3-p**2) == 0
    assert F(1,3)-F(2,25)/(3*F(3,5)) == F(13,45)
    assert F(13,45)*(5*pi_lo/4-3) > 1-pi_lo/4
    # Projection onto two members of the regular pattern
    pair = sy.Matrix([[1,-sy.Rational(1,3)],[-sy.Rational(1,3),1]])
    col = -sy.ones(2,1)/3
    assert (col.T * pair.inv() * col)[0] == sy.Rational(1,3)
    for k in range(5,17):
        upper = (F(4) if k == 5 else F(19,4) if k == 6 else
                 F(3*k+1,4) + (F(3,4) if k == 16 else 0))
        assert F(8,9)*upper**2 < (k*pi_lo/4)**2
    assert unsigned_four([F(8,9)]*6) is not None  # regular tetrahedron
    assert unsigned_four([1]*6) is None  # four perpendicular directions
    assert unsigned_four([1,1,F(2,3),1,F(2,3),F(2,3)]) is not None
    assert unsigned_four([0,0,0,1,1,1]) is None
    print('OK  Schur identities, signed constants and unsigned examples')


if __name__ == '__main__':
    check_algebra()
    check_lower()
    check_ceiling()
    check_four()
