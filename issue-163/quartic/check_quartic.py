# Checks for the scalar identities and exponents in quartic.tex.
"""Symbolic checks for Sharp quartic stability for orientable circle fillings.

Requires Python 3 and SymPy.  This checks only the stated algebra and exponents,
not analytic estimates, existence of constants, or the geometry of a filling.
"""
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without Python's -O flag.")


def zero(expr):
    v = sp.factor(sp.simplify(expr))
    assert v == 0, v


def inverse():
    # On even spherical harmonics of degree 2n, the normalized Funk transform
    # has multiplier P_{2n}(0). Apply the inverse latitude formula to zonal
    # harmonics at the north pole. The second check is the induction for all n.
    w = sp.symbols("w", real=True)
    for n in range(17):
        P = sp.legendre(2*n, w)
        c = P.subs(w, 0)
        B = c-sp.integrate(sp.cancel((P-c)/w**2), (w, 0, 1))
        zero(c*B-1)
    # For p of fixed latitude a test v(q)=(q.p)^(2n) has great circle mean
    # c_n (1-w^2)^n, c_n = binom(2n,n)/4^n.  The inverse at p for n>0 is
    # 2n c_n * integral_0^1 (1-w^2)^(n-1) dw after integration by parts.
    n = sp.symbols("n", positive=True)
    zero((n+1)/n * (2*n+1)/(2*n+2) * 2*n/(2*n+1) - 1)
    assert Q(2)*Q(1,2) == 1
    print("Inverse Funk formula: zonal harmonics through degree 32 and monomial recurrence pass.")


def radial():
    r, a, b, y = sp.symbols("r a b y", positive=True)
    L = (1-r**2/(2*a**2))/(1+r**2/a**2)**sp.Rational(5,2)
    M = r**2/(2*(1+r**2/a**2)**sp.Rational(3,2))
    zero(sp.diff(M,r)-r*L)
    assert sp.limit(M,r,sp.oo) == M.subs(r,0) == 0
    u = r+L
    S = u**2-r**2
    primitive = r*L**2+L**3/3+2*M
    zero(sp.diff(primitive,r)-S*sp.diff(u,r))
    zero(primitive.subs(r,0)-sp.Rational(1,3))
    zero(sp.limit(S*u**2,r,sp.oo)+a**3)
    # Two more powers of decay in the remainder.
    zero(sp.limit((S+a**3/u**2)*u**4,r,sp.oo)-sp.Rational(9,2)*a**5)
    # y = cos(theta) in the radial Abel transform.
    F = y/((1+b)*sp.sqrt(1+b-b*y**2))
    G = (1+b-b*y**2)**(-sp.Rational(3,2))
    zero(sp.diff(F,y)-G)
    zero(G+b*sp.diff(G,b) - (1-b*(1-y**2)/2)/(1+b-b*y**2)**sp.Rational(5,2))
    integral = F.subs(y,1)-F.subs(y,0)
    zero(integral+b*sp.diff(integral,b)-1/(1+b)**2)
    # Verify the slope bound for the concrete plotted choice A0 = 4.
    # L'(r) = 3x(x^2-4)/(2 A0 (1+x^2)^(7/2)) for x=r/A0.
    x = sp.symbols("x", positive=True)
    zero(sp.diff(L,r).subs(r,a*x) - 3*x*(x**2-4)/(2*a*(1+x**2)**sp.Rational(7,2)))
    # 4^2*(1+v)^7 - 9v(v-4)^2 is positive for v=x^2 >= 0.
    v = sp.symbols("v")
    diff = sp.expand(16*(1+v)**7 - 9*v*(v-4)**2 - 16*(v-1)**2)
    assert all(c >= 0 for c in sp.Poly(diff,v).all_coeffs())
    print("Zero integral, fourth-order tail, slope and exact Abel action pass.")


def seam():
    # k, p, q are the first three entries of the jet of k.  u=t^2.
    u, k, p, q, s = sp.symbols("u k p q s", real=True)
    c = p/((1-u*k*k)**2+u*p*p)
    dc = sp.diff(c,k)*p+sp.diff(c,p)*q
    a_phi = 1+u*(dc*(s-k)-c*p)
    m = a_phi**2/(1-u*s*s) + u*(1-u*s*s)*c*c
    zero(m.subs(u,0)-1)
    zero(sp.diff(m,u).subs(u,0)-(s*s+2*q*(s-k)-p*p))
    speed2 = 1-u*k*k+u*p*p/(1-u*k*k)
    zero(m.subs(s,k)*speed2-1)
    zero(a_phi.subs(s,k)/(1-u*k*k)-1/speed2)
    zero((1-u*k*k)*c-p/speed2)
    print("Seam speed, tangent gradient and angular correction pass.")


def scales():
    # Every pair here gives powers of s=eps^(1/4) and R respectively.
    # The strip has R>=s.  A factor s^a R^b is O(R^3) for a>=0, a+b>=3.
    for a,b in [(4,-1), (2,1), (0,3), (4,0)]:
        assert a>=0 and a+b>=3
    h = Q(4,3)
    assert 4-2*h == 2-h/2 == h   # eps/h^2 and sqrt(eps)/sqrt(h)
    assert 3*h/2 == 2              # R <= C s^(2/3) implies R^3 <= C s^2
    # If X=m R^2 satisfies X<=c(s^2+s^4/X), then X/s^2 is bounded.
    x, c = sp.symbols("x c", positive=True)
    root = (c+sp.sqrt(c*c+4*c))/2
    zero(root**2-c*root-c)
    # Compact-disk factor in the derivative of arcsine.
    X, Y = sp.symbols("X Y", real=True)
    zero(1-X**2-(1-X**2-Y**2)*(1+Y**2/(1-X**2-Y**2)))
    print("Scale balances and third-mode multiplier pass.")


if __name__ == "__main__":
    inverse()
    radial()
    seam()
    scales()
