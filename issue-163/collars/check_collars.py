#!/usr/bin/env python3
"""Exact scalar checks for Boundary collars and odd functions.

Run with Python 3 and SymPy 1.13.3, without optimization. The code verifies
identities and bounds in the manuscript. No surfaces are discretized. The
geometric, variational and compactness arguments are in the proof.
"""
import sympy as s
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assert.")


def equal(left, right):
    difference = s.factor(s.together(left - right))
    assert difference == 0, difference


def weights():
    x, a, ell, v = s.symbols("x a ell v", positive=True)
    c = s.sqrt(1-x*x)
    h = s.log(1+x/a)
    t = x/(a+x)
    q = (h/(x*ell))**2
    p = -c*s.diff(q, x)/2
    equal(p, c*h*(h-t)/(x**3*ell**2))
    equal(c*p+x*q, -s.diff(c**2*q, x)/2)
    equal(c*q-x*p, c*h*t/(x**2*ell**2))
    equal((c*p+x*q)**2+(c*q-x*p)**2, p**2+q**2)
    equal((c*q-x*p)**2/(2*c*p), h*t**2/(2*x*ell**2*(h-t)))
    # -log(1-v) >= v/(1-v/2), hence h-t >= h*t/2.
    equal(s.diff(-s.log(1-v)-v/(1-v/2), v), v**2/((1-v)*(2-v)**2))
    equal(h*t**2/(2*x*ell**2*(h*t/2)), 1/((a+x)*ell**2))
    equal(s.diff(h/ell**2, x), 1/((a+x)*ell**2))
    equal(q.subs({ell: s.log(1+1/a), x: 1}), 1)
    q0 = s.limit(q, x, 0, dir="+")
    dq0 = s.limit(s.diff(q, x), x, 0, dir="+")
    equal(q0, 1/(a*ell)**2)
    equal(dq0, -1/(a**3*ell**2))
    equal(q0**2+dq0**2/4, (1+1/(4*a*a))/(a**4*ell**4))
    equal(-s.diff(q**2+p**2, x)/2,
          -q*s.diff(q, x) + x*s.diff(q, x)**2/4
          - c**2*s.diff(q, x)*s.diff(q, x, 2)/4)
    # The limiting weights come from q=x^(-2).
    equal(x**(-4)+c**2*x**(-6), x**(-6))
    equal(-s.diff(x**(-3), x), 3*x**(-4))
    print("Logarithmic weight, remainder, endpoints and limiting density verified")


def signed_area():
    F = s.Matrix(s.symbols("f0 f1"))
    N = s.Matrix(s.symbols("n0 n1"))
    T = s.Matrix(s.symbols("t0 t1"))
    a, b, m = s.symbols("alpha b m", real=True)
    rotate = s.Matrix([[0, -1], [1, 0]])
    U = a*m*F+b*N
    V = b*m*F-a*N
    J = lambda A, B: A[0]*B[1]-A[1]*B[0]
    sq = lambda X: X.dot(X)
    equal(T.dot(rotate*U), a*m*J(F, T)+b*J(N, T))
    equal(sq(U)+sq(V), (a*a+b*b)*(m*m*sq(F)+sq(N)))
    for i in range(2):
        equal(a*U[i]+b*V[i], (a*a+b*b)*m*F[i])
    d = 1-T.dot(rotate*U)
    rhs = 2-sq(F)-sq(N)-sq(T)+(1-m*m)*sq(F)+sq(V)+sq(T-rotate*U)
    equal(rhs-2*d, (a*a+b*b-1)*(m*m*sq(F)+sq(N)))
    z = s.symbols("z", real=True)
    equal(1-z*z*(2-z*z), (z*z-1)**2)
    equal((z*z-1)**2-(z-1)**2, z*(z+2)*(z-1)**2)
    # Fourier projection of cos(t-s) is e_t.
    t, u = s.symbols("t u", real=True)
    for f in [s.cos, s.sin]:
        equal(s.integrate(s.cos(t-u)*f(u), (u, 0, 2*s.pi))/s.pi, f(t))
    print("Signed area, square completion and boundary trace verified")


def cutting_and_perturbation():
    # Use pi > 3. Costs below are upper bounds with this substitution.
    assert 16 < 64
    assert 4 * Q(3, 2) / Q(1, 2) == 12 < 16
    assert Q(256, 10_000*6) < Q(1, 2)
    assert 256*4 == 1024
    assert 8*Q(1, 80) < Q(1, 2)
    # K^(-1)/b and b^2 K go to zero for b=K^(-3/4).
    e = Q(3, 4)
    assert 1-e > 0 and 2*e-1 > 0
    # Euler genus sum for n pieces and k cut curves, b1 = k-n+1.
    n, k, j = s.symbols("n k j", integer=True)
    equal(2*n-(2-j+2*k), j-2*(k-n+1))
    print("Dyadic cut costs, genus identity and perturbation exponents verified")


def interval():
    z, t = s.symbols("z t", positive=True)
    L = (1-t)*z/(1-z*z)
    R = t/(1+z)
    equal(L.subs(z, t), R.subs(z, t))
    equal(s.diff((1-z*z)*L, z), 1-t)
    equal(s.diff((1-z*z)*R, z), -t)
    energy = lambda v: (1-z*z)*s.diff(v, z)**2-2*v**2
    equal(energy(z), 1-3*z*z)
    equal(energy(L), (1-t)**2*(1+3*z**4)/(1-z*z)**3)
    equal(energy(R), -t**2*(1+3*z)/(1+z)**3)
    equal(energy(L).subs(z, t), (1+3*t**4)/((1-t)*(1+t)**3))
    equal(Q(1, 4)*Q(1, 3), Q(1, 12))
    a = s.symbols("a", positive=True)
    equal((3-a/10)*(Q(1, 3)-a/18)-(1-a/5), a**2/180)
    print("Interval test and conversion of band excess to moment gap verified")


if __name__ == "__main__":
    weights()
    signed_area()
    cutting_and_perturbation()
    interval()
