#!/usr/bin/env python3
"""Exact algebra for A sharp comparison for squared crossing sines.

Run with Python 3 and SymPy 1.13.3. This script checks formulas in the
paper. It does not verify the measure or geometric arguments.
"""
from itertools import product
import sympy as s
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assert.")


def equal(lhs, rhs):
    diff = s.factor(s.together(lhs-rhs))
    assert diff == 0, diff


def coefficients():
    a, k, X, R = s.symbols("a k X R", positive=True)
    # Integral from 0 to R of sin(a(R-t))*cos(Xt) solves the indicated
    # ODE in R with zero Cauchy data.
    J = a*(s.cos(a*R)-s.cos(X*R))/(X**2-a**2)
    equal(J.diff(R, 2)+a*a*J, a*s.cos(X*R))
    equal(J.subs(R, 0), 0)
    equal(J.diff(R).subs(R, 0), 0)
    L = (1-s.cos(X*R))/X**2
    equal(L.diff(R, 2), s.cos(X*R))
    equal(L.subs(R, 0), 0)
    equal(L.diff(R).subs(R, 0), 0)
    equal((3*(-1/(X**2-1))-(-3/(X**2-9)))/4,
          6/((X**2-1)*(X**2-9)))
    D = s.sin(R)*(1-s.cos(R))-3*s.cos(R)*(R-s.sin(R))
    equal(s.trigsimp(D.diff(R)-(1-s.cos(R))**2
                     -3*s.sin(R)*(R-s.sin(R))), 0)
    equal(s.limit(s.sin(R)**3/(R-s.sin(R)), R, 0), 6)
    zero = Q(2, 3)-s.cos(R)+s.cos(R)**3/3-k*(R**2/2+s.cos(R)-1)
    equal(zero.subs(R, 0), 0)
    equal(s.trigsimp(zero.diff(R)-s.sin(R)**3+k*(R-s.sin(R))), 0)
    u, w, q = s.symbols("u w q")
    d = 1-w
    A = (Q(3, 4)+k)*(1-u)/d-Q(3, 4)
    coeff = ((Q(3, 4)+k)*(u-q)/(X**2-1)
             -Q(3, 4)*(w-q)/(X**2-9)-k*(1-q)/X**2)
    tail = (1-q)*((6-k)*X**2+9*k)/(X**2*(X**2-1)*(X**2-9))
    equal(coeff, d*(6/((X**2-1)*(X**2-9))-A/(X**2-1))-tail)
    print("Fourier coefficients, test sign derivative and exact remainder OK.")


def curve():
    # u = cos R and v = sin R, with v^2 = 1-u^2.
    u, v, R = s.symbols("u v R")
    d = 1-(4*u**3-3*u)
    equal(d, (1-u)*(1+2*u)**2)
    k = v**3/(R-v)
    A = (Q(3, 4)+k)*(1-u)/d-Q(3, 4)
    e = (Q(2, 3)-u+u**3/3-k*(R**2/2+u-1))/d
    xcotx = R*v/(2*(1-u))
    z = (1-u)/(1+u)
    diff = A*(1-xcotx)-e-2*xcotx/(3-z)+Q(2, 3)
    num = s.cancel(diff).as_numer_denom()[0]
    equal(s.rem(num, v**2+u**2-1, v), 0)
    t, I = s.symbols("t I")
    H = t*(Q(1, 3)-t*I)
    equal(2*(1-H)/(3-t)-Q(2, 3), 2*t*t*I/(3-t))
    equal(1/(3-t)-1/(1+t)+2/(3*(1+t)), 4*t/(3*(3-t)*(1+t)))
    equal(2*Q(1, 5)/(3*Q(1, 3)**2), Q(6, 5))
    print("Grid contact, logarithmic derivative bound and limiting ratio 6/5 OK.")


def triples():
    a, b, d = s.symbols("a b d")
    equal(1-(1-a)*(1-b)-a*b/2, a+b-3*a*b/2)
    # On misses of a base edge the prediction is the other base edge.
    # The two linear terms vanish in expectation by label exchange.
    p = s.symbols("prediction")
    for i, j, l in product([0, 1], repeat=3):
        x, y, z = a*i, b*j, d*l
        r = p if i*j else x+y
        linear = (1-i)*(z-y)+(1-j)*(z-x)
        equal(i*j*l*(z-r),
              z-r-linear+(1-i)*(1-j)*z+i*j*(1-l)*r)
    x, y, z, r, t = s.symbols("x y z r t")
    M = s.Matrix([[x, z, r], [z, y, t], [r, t, 1-x-y]])
    E = M-s.eye(3)/3
    equal(1-s.trace(M*M), Q(2, 3)-s.trace(E.T*E))
    P = s.diag(0, 0, 1)-s.eye(3)/3
    equal(s.trace(P.T*P), Q(2, 3))
    U, V, c, p, t = s.symbols("U V c p t")
    equal(U**2+V**2-Q(3, 2)*U**2*V**2-U*V/2,
          (U-V)**2+Q(3, 2)*U*V*(1-U*V))
    equal(U*V-U-V+1, (1-U)*(1-V))
    equal(2*(1/c-1)+t*(1-p)-t*(1-c*p),
          (1-c)*(2/c-t*p))
    equal((d-a-b+3*a*b/2)+(b-d-a+3*d*a/2)+(a-b-d+3*b*d/2),
          3*(a*b+b*d+d*a)/2-a-b-d)
    print("Random placements, all eight meeting patterns and covariance trace OK.")


def ranks():
    N, delta = s.symbols("N delta")
    equal((1+(N-1)*(Q(1, 3)-delta))/N-Q(1, 3),
          Q(2, 3)/N-(N-1)*delta/N)
    x, y, z, u, v, w = s.symbols("x y z u v w")
    S = s.Matrix([[x, u, v], [u, y, w], [v, w, z]])
    C = s.Matrix([[y-u*u/x, w-u*v/x], [w-u*v/x, z-v*v/x]])
    equal(S.det(), x*C.det())
    equal(s.Matrix([[0, w], [w, 0]]).det(), -w*w)
    for k in (5, 7):
        assert 5**5 < 2**k*k*s.factorial(k)
        for j in (k-1, k):
            assert s.factorial(j)*j*2**(j-1) < 2**k*k*s.factorial(k)
    e = s.symbols("e")
    equal((1-e)**2/3-3*e-(Q(1, 3)-4*e), e*(e+1)/3)
    assert Q(4, 64) < Q(1, 8)
    print("Finite sample normalization and Schur complement identities OK.")


if __name__ == "__main__":
    coefficients()
    curve()
    triples()
    ranks()
    print("All exact checks passed.")
