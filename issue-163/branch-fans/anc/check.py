"""Exact and symbolic checks for the paper on branching and concentration.

Run with Python 3 and SymPy. The checks exercise the local formulas and
the numerical enclosure only. The analytic arguments are in the paper.
"""
from fractions import Fraction as Q
from math import factorial
import sympy as S


def enclosure():
    def exp_bound(x):
        a = sum(x**i / factorial(i) for i in range(25))
        return a, a + x**25 / (factorial(25)*(1-x/26))

    lo, hi = Q('2.39935728051'), Q('2.39935728052')
    assert 2 < lo < hi < 3
    assert (lo-2)*exp_bound(lo)[1] < lo+2
    assert (hi-2)*exp_bound(hi)[0] > hi+2
    assert Q('0.30518346') < 1-4/lo**2 < 1-4/hi**2 < Q('0.30518347')
    assert Q('2.27671753') < 4/(hi**2-4) < 4/(lo**2-4) < Q('2.27671754')
    print("Proved by rational bounds: 0.30518346 < alpha_* < 0.30518347")
    print("Proved by rational bounds: 2.27671753 < R < 2.27671754")


def vanish(expression):
    if isinstance(expression, S.MatrixBase):
        for z in expression:
            vanish(z)
        return
    assert S.trigsimp(S.simplify(S.expand_trig(expression))) == 0, expression


def graphs():
    # Graph variation of (y,theta) by (eta,xi) at fixed first coordinate.
    u, th, ls, lss, lsy, lyy, eta, xi = S.symbols('u th ls lss lsy lyy eta xi')
    c = S.cos(th)
    etap = xi/c**2
    xip = (lyy-lsy*S.tan(th))*eta - ls*etap
    vanish(u*ls/c*eta + u*c*etap - u/c*(xi + ls*eta))
    vanish(xip + (lss + lsy*S.tan(th))*eta + ls*etap - (lss+lyy)*eta)


def polar():
    t = S.Symbol('t', real=True)
    J = S.Function('J')(t)
    for f in [S.cos(2*t), S.sin(2*t)]:
        vanish((J.diff(t)*f - J*f.diff(t)).diff(t) - (J.diff(t, 2)+4*J)*f)
    vanish(2*S.sin(t)**2 - (1-S.cos(2*t)))
    # J=sin(t), k=1 on the round sphere.
    assert S.integrate(S.sin(t), (t, 0, S.pi)) == 2
    assert S.integrate(3*S.sin(t)**3, (t, 0, S.pi)) == 4
    G = -S.sin(2*t)/4
    vanish(G.diff(t, 2)+4*G)
    assert G.subs(t, 0) == G.subs(t, S.pi) == 0
    assert G.diff(t).subs(t, 0) + G.diff(t).subs(t, S.pi) == -1
    vanish(G**2 - (1-S.cos(4*t))/32)
    assert 32 * (1 + 1 + 2**2) == 192


def transfers():
    # x'=2(1+x^2), j=psi(x)/sqrt(1+x^2)
    x = S.Symbol('x', real=True)
    psi = S.Function('psi')(x)
    dt = lambda f: 2*(1+x*x)*f.diff(x)
    j = psi/S.sqrt(1+x*x)
    vanish(dt(dt(j))+4*j-4*(1+x*x)**S.Rational(3, 2)*psi.diff(x, 2))
    A = S.Matrix([[1, -x], [0, 1]])
    rho = S.Symbol('rho')
    vanish((A.diff(x)+A*S.Matrix([[0, 1], [rho, 0]]))*A.inv()
           - rho*S.Matrix([-x, 1])*S.Matrix([[1, x]]))
    a, b = S.symbols('a b', real=True)
    y = (a+b*x)/S.sqrt(1+x*x)
    for sign in (-1, 1):
        vanish(S.limit(y, x, sign*S.oo)-sign*b)
        vanish(S.limit(dt(y), x, sign*S.oo)+2*sign*a)

    z, h, c = S.symbols('z h c', positive=True)
    shift = S.Matrix([[1, -z/(2*h)], [0, 1]])
    block = S.Matrix([[S.cosh(z), S.sinh(z)/h], [h*S.sinh(z), S.cosh(z)]])
    B = shift*block*shift
    price = z*S.sinh(z)-2*S.cosh(z)+2
    vanish(2-B.trace()-price)
    vanish(B.det()-1)
    vanish(B[0, 0]-B[1, 1])
    vanish(B[1, 0].subs(h, c/S.sinh(z))-c)
    M = S.Matrix([[a, (a*a-1)/c], [c, a]])
    vanish(M.subs(a, -a)*M + S.eye(2))


def optimization():
    v, z, p, u = S.symbols('v z p u', positive=True)
    # Primitives after u = cosh v on the unsaturated interval.
    f = (v-S.tanh(v))/S.sinh(z)
    g = S.sinh(z)*(v-S.tanh(v))-(S.cosh(v)+1/S.cosh(v)-2)
    vanish(f.diff(v) - S.tanh(v)**2/S.sinh(z))
    vanish(g.diff(v) - S.tanh(v)**2*(S.sinh(z)-S.sinh(v)))
    vanish(f.subs(v, z) + 1/S.cosh(z) - z/S.sinh(z))
    vanish(g.subs(v, z) - (z*S.sinh(z)-2*S.cosh(z)+2))
    value = p/u**2 + (1-u**(-2))*(1/p-1)/S.sinh(z)**2
    vanish(value.diff(p).subs(p, S.sqrt(u*u-1)/S.sinh(z)))
    vanish(value.diff(p, 2)-2*(1-u**(-2))/(p**3*S.sinh(z)**2))
    # e^z = (z+2)/(z-2) at the root.
    e = (z+2)/(z-2)
    vanish((e-1/e)/(2*z)-4/(z**2-4))
    vanish(1/(1+4/(z**2-4)) - (1-4/z**2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    enclosure()
    graphs()
    polar()
    transfers()
    optimization()
    print("All symbolic identities passed.")
