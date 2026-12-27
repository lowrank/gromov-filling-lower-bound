#!/usr/bin/env python3
"""Exact scalar checks for Random zero sets and antipodal distance profiles.

Run with Python 3 and SymPy 1.13.3. No floating point or sampled parameter grid.
This checks calculations in the proof. It does not verify the geometric inputs,
smooth approximation, coarea, or the spectral argument for general measures.
"""
import sympy as sp
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assert.")


def equal(left, right):
    difference = sp.factor(sp.together(left - right))
    assert difference == 0, difference


def arctan_partial(x, n):
    return sum((-1)**k * x**(2*k+1) / (2*k+1) for k in range(n))


def bounds_for_pi():
    # Machin's identity and alternating Taylor brackets.
    x, y = Q(1, 5), Q(1, 239)
    t = 2*x / (1-x*x)
    t = 2*t / (1-t*t)
    equal((t-y) / (1+t*y), 1)
    low = 16*arctan_partial(x, 4) - 4*arctan_partial(y, 3)
    high = 16*arctan_partial(x, 5) - 4*arctan_partial(y, 2)
    assert Q(314, 100) < low < high < Q(22, 7)
    return Q(314, 100), Q(22, 7)


def geometry():
    t, b, phi, L2, d = sp.symbols("t b phi L2 d", positive=True)
    area = 2*sp.pi/(1+d)
    cap = sp.integrate(t**2 * sp.sin(2*t), (t, 0, sp.pi/2))
    equal(cap, (sp.pi**2-4)/8)
    m = sp.pi*cap/(2*area)
    equal(m, (sp.pi**2-4)*(1+d)/32)
    equal(2*(1-m)*(1+d)/(sp.pi*m),
          64/(sp.pi*(sp.pi**2-4))-2*(1+d)/sp.pi)
    # phi^2 = exp(-z^2)/(2*pi). Check the squared Gaussian identity.
    p2 = 4*b**2*phi**2/(1-4*L2*b**2*phi**2)
    equal(phi**2*(1+L2*p2), p2/(4*b**2))
    equal(sp.integrate((1-sp.sin(t))*sp.sin(2*t), (t, 0, sp.pi/2)), Q(1, 3))
    print("Ball integral, sphere map, Gaussian identity and round moment verified")


def interval():
    a, z, P = sp.symbols("a z P", positive=True)
    left, right = (1-a)*z/(1-z**2), a/(1+z)
    equal(left.subs(z, a), right.subs(z, a))
    equal(sp.diff((1-z**2)*left, z), 1-a)
    equal(sp.diff((1-z**2)*right, z), -a)

    def form(u):
        return (1-z**2)*sp.diff(u, z)**2-2*u**2

    equal(form(z), 1-3*z**2)
    equal(form(left), (1-a)**2*(1+3*z**4)/(1-z**2)**3)
    equal(form(right), -a**2*(1+3*z)/(1+z)**3)
    equal(form(left).subs(z, a), (1+3*a**4)/((1-a)*(1+a)**3))
    equal(sp.diff((P-a)**2/P, P), (P-a)*(P+a)/P**2)
    print("Interval indicator, both diagonal integrands and monotonicity verified")


def scale():
    lo, hi = bounds_for_pi()
    D = Q(7, 25)
    assert 4/lo-1 < D
    # Bound (1+d)G from both sides for 0 < d <= D.
    assert 64/(hi*(hi**2-4)) - 2*(1+D)/lo > 2*(1+D)
    assert 64/(lo*(lo**2-4)) - 2/hi < Q(20, 7)
    d, a = sp.symbols("d a", positive=True)
    w = 5*d/(7*(1+d))
    equal(w/(1-w), 5*d/(7+2*d))
    # Use 173/100 < sqrt(3), the decreasing Taylor remainder bound
    # sin(t) <= t - t^3/6 + t^5/120 for 0 <= t <= 1, and b^2=d/4.
    root = Q(173, 100)
    assert root**2 < 3
    c = 5/(14*root)
    A = Q(3, 10)
    assert D*(1+c*D)**2/4 < A**2
    assert Q(1, 6)-Q(1, 120) > Q(1, 7)
    assert c-Q(1, 28) < Q(7, 40)
    Jgap = 2-4*a-2*a**2-4*a**3-12*a**5
    equal((1-a)*(1+a)**3 - (1+4*a**2)*(1+3*a**4), a*Jgap)
    assert Jgap.subs(a, A) > 0
    gain = 1-Q(7, 40)
    equal(gain/2, Q(33, 80))
    equal(gain**2/2, Q(1089, 3200))
    assert gain**2/6 > Q(1, 9)
    print("Scale, tube excess 33/80 and moment coefficient 1/9 verified")


def example():
    s, z, d = sp.symbols("s z d", positive=True)
    moment = lambda k: ((1+d)*sp.integrate(z**k, (z, 0, s)) +
                        (1-d)*sp.integrate(z**k, (z, s, 2*s)) +
                        sp.integrate(z**k, (z, 2*s, 1)))
    equal(moment(0), 1)
    equal(1-3*moment(2), 6*d*s**3)
    equal((1-3*moment(2)).subs(s, 2*sp.sqrt(d)), 48*d**Q(5, 2))
    D, S = Q(1, 100), Q(1, 5)
    assert S**2 == 4*D and 2*S < 1
    assert 2 > (1+D)**3
    assert 3*(Q(1, 3)+(1+D)**3/6)**2 < 1
    assert 4/(1+D)**2 > 3
    assert (1-D)-(1+D)/6 > Q(3, 4)
    assert 2*(1+2*S/Q(173, 100))**2 < 4
    equal((6*d*s**3*Q(3, 4)-4*d**2*s).subs(d, s**2/4), 14*s**5/16)
    print("Example mass, deficit 48*d^(5/2), band and form estimates verified")


def mixtures():
    q, r, w = sp.symbols("q r w", positive=True)
    equal(sp.integrate(r**2*sp.exp(-r**2/2), (r, 0, sp.oo)), sp.sqrt(sp.pi/2))
    # Ball layer integral, after removal of the factor 1+d.
    mass = sp.integrate((q/sp.sqrt(3)+r)*r**2/2,
                        (r, 0, (1-q)/sp.sqrt(3)))
    equal(mass, (1-q)**3*(3+q)/216)
    equal(((1-w)/(2*w)-1)/(Q(1, 3)-w), 3/(2*w))
    for t, dmax, coefficient, first, root2 in [
        (Q(1, 7), Q(7, 25), Q(1, 24), Q(22, 2401), 73),
        (Q(1, 2), Q(1, 100), Q(1, 6), Q(7, 3456), Q(11, 2)),
    ]:
        equal(mass.subs(q, t), first)
        equal((3-t**2)/(2*t**2), root2)
        assert first*(1+dmax) >= coefficient*dmax
        assert (coefficient*9/(2*t**2)-1)**2 <= root2
    equal(Q(1, 24)/6, Q(1, 144))
    equal(Q(1, 6)/6, Q(1, 36))
    print("Gaussian radius, mixture alternatives and density constants verified")


if __name__ == "__main__":
    geometry()
    interval()
    scale()
    example()
    mixtures()
