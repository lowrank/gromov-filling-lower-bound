"""Exact checks accompanying The area excess of circle fillings.

Run with Python 3 and SymPy. This checks formulas and finite examples only.
Compactness, Sobolev estimates, uniform limits and the geometric arguments
are proved in the paper. This script neither proves them nor computes Theta.
"""
from functools import reduce
from math import comb
from sympy import (
    E, I, Matrix, Rational, cancel, cos, diff, expand, integrate, legendre,
    pi, simplify, sin, sqrt, symbols, trigsimp,
)


def same(left, right):
    error = cancel(expand(left - right))
    if error != 0 and simplify(error) != 0:
        raise AssertionError((left, right, error))


def pointwise():
    # Resolve dF into components along and perpendicular to e_a.
    rho, u, v, L, f, dot = symbols("rho u v L f dot", real=True)
    same((rho - 1)**2 + 2*(rho - u),
         rho**2 - u**2 - v**2 + (u - 1)**2 + v**2)
    # f denotes mean |df_a|^2, L denotes mean |df_a|.
    same(rho**2 + f - 2*dot, (rho-L)**2 + f-L**2 + 2*(rho*L-dot))
    # The difference in the interpolation estimate is a square.
    c, x, y, b = symbols("c x y b", real=True)
    gap = c*x**2 + (1-c)*y**2 + 2*y*b + b**2/(1-c) - (c*x+(1-c)*y+b)**2
    same(gap, c/(1-c)*((1-c)*(x-y)-b)**2)
    # Half of the real Dirichlet energy minus signed area.
    p, q, r, s = symbols("p q r s", real=True)
    same((p*p+q*q+r*r+s*s)/2 - (p*s-q*r), ((p-s)**2+(q+r)**2)/2)
    print("Pointwise energies and cutoff square verified.")


def spherical():
    r, t = symbols("r t", positive=True)
    cap = integrate(2*pi*t * (2/(1+t*t))**2, (t, 0, r))
    same(cap/(2*r)**2, pi/(1+r*r))
    # Differential of central projection's inverse, for direction (p,q).
    x, y, p, q = symbols("x y p q", real=True)
    den = 1 + x**2 + y**2
    point = Matrix([x, y, 1])/sqrt(den)
    tangent = p*point.diff(x) + q*point.diff(y)
    same(den**2*tangent.dot(tangent), p**2+q**2+(x*q-y*p)**2)
    # For the flux at x=(sin t,0,cos t), q_a projects to the tangent
    # coordinates (cos t cos a, sin a) in an oriented orthonormal frame.
    a = symbols("a", real=True)
    X, Y = cos(t)*cos(a), sin(a)
    same(trigsimp(X*diff(Y, a) - Y*diff(X, a)), cos(t))
    same(trigsimp(X**2 + Y**2 + (sin(t)*cos(a))**2), 1)
    # Centered coordinate change on the collar, with b and B conjugate.
    b, B, z = symbols("b B z")
    w = b + z
    same((w-b)/(1+B*w), z/(1+B*b+B*z))
    same(diff((w-b)/(1+B*w), z), (1+B*b)/(1+B*b+B*z)**2)
    print("Spherical area, projection speed, flux weight and charts verified.")


def modes():
    # t = exp(i(theta-a)), s = exp(i a). Check Lambda = exp(2 i m theta).
    # Conjugation gives the negative frequencies. The factor s^(2m) in the
    # flux makes the joint angular mean vanish at fixed theta-a.
    t, s = symbols("t s", nonzero=True)
    sine, cosine = (t-1/t)/(2*I), (t+1/t)/2
    for m in range(1, 33):
        u = -2*I*s**(2*m)*sum(t**(2*j+1) for j in range(m))
        same(sine*u, s**(2*m)*(1-t**(2*m)))
        same(-I*t*diff(sine*u, t), 2*I*m*(s*t)**(2*m))
        same(expand(cosine*u).coeff(s, 0), 0)
        same(legendre(2*m, 0), Rational((-1)**m*comb(2*m, m), 4**m))
    # The two real examples, in terms of X=exp(i theta) and S=exp(i a).
    X, S = symbols("X S", nonzero=True)

    def C(z):
        return (z+1/z)/2

    def Sn(z):
        return (z-1/z)/(2*I)

    same(-2*C(X*S)*Sn(X/S), Sn(S**2)-Sn(X**2))
    same((-2*C(X**3*S)-2*C(X*S**3))*Sn(X/S), Sn(S**4)-Sn(X**4))
    print("32 angular transport modes and even Legendre factors verified.")
    print("Both real angular examples verified.")


def monodromy():
    # A tuple lists the images of 0,1,2. Composition acts right to left.
    def compose(a, b):
        return tuple(a[i] for i in b)

    ident, c = (0, 1, 2), (1, 2, 0)
    t12, t23 = (1, 0, 2), (0, 2, 1)
    ts = (t12, t23, t12, t12, t23, t23)
    if reduce(compose, ts) != c or reduce(compose, (c, c)+ts) != ident:
        raise AssertionError("meridian product or core relation")
    if len({0, c[0], c[c[0]]}) != 3:
        raise AssertionError("cover is not transitive")
    chi = 3 - len(ts)
    same(chi, -3)
    same((1-chi)*Rational(1, 2), 2)
    t = symbols("t", positive=True)
    same((2*t**Rational(1, 3))**2, 4*t**Rational(2, 3))
    print("Cubic monodromy, Euler characteristic, genus and area exponent verified.")


def competitors():
    a, r = symbols("a r", positive=True)
    # Planar annulus (Section 8), square torus collar (Section 11).
    same(integrate(2*pi*r*(E/r)**2, (r, 1, E)) - pi*E**2, pi*E**2)
    area = integrate(2*pi/r, (r, a, a*E))
    same(area, 2*pi)
    same((area-pi)/(1/(2*E))**2, 4*pi*E**2)
    # The charge outside radius R for the pure angular continuation.
    R = symbols("R", positive=True)
    same(integrate(2*pi/r**3, (r, R, R+1)), pi/R**2-pi/(R+1)**2)
    print("Planar and torus competitors and annular tail integral verified.")


if __name__ == "__main__":
    pointwise()
    spherical()
    modes()
    monodromy()
    competitors()
