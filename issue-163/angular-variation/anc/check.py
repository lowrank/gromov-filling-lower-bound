"""Local algebra and exact examples for Angular variation and area.

Run with Python 3 and SymPy. This does not verify the analytic arguments.
"""
import sympy as S


def vanish(expression):
    if isinstance(expression, S.MatrixBase):
        for entry in expression:
            vanish(entry)
        return
    assert S.trigsimp(S.simplify(S.expand_trig(expression))) == 0, expression


def rational_recovery():
    # Transition exponents give simple poles, simple zeros and double zeros.
    z = S.Symbol("z")
    for A, B in [
        (1+z, 1-z),
        ((1-z)**2, 1+z*z),
        ((1+z)**2*(1-z), (1+z*z)*(1-S.I*z*S.Rational(1, 2))),
        ((1-z*z)**2, 1+z**4),
    ]:
        d = S.degree(B, z)
        assert S.degree(A, z) == d and S.gcd(A, B) == 1
        assert A.subs(z, 0) == B.subs(z, 0) == 1
        first = S.series(A/B, z, 0, 2*d+1).removeO().expand()
        c = [first.coeff(z, j) for j in range(2*d+1)]
        mat = S.Matrix(d, d, lambda i, k: c[d+i-k])
        rhs = S.Matrix([-c[j] for j in range(d+1, 2*d+1)])
        assert mat.det() != 0
        coeff = mat.inv()*rhs
        vanish(1+sum(coeff[k]*z**(k+1) for k in range(d))-B)
        recovered = S.series(first*B, z, 0, d+1).removeO()
        vanish(recovered-A)


def circle_atoms():
    # The matrix indexes match the Fourier convention in the level lemma.
    z = S.Symbol("z")
    points = [S.Integer(1), S.I, S.Rational(3, 5)-S.I*S.Rational(4, 5), -S.I]
    weights = [S.Rational(1, 9), S.Rational(2, 13), S.Rational(4, 7), S.Rational(1, 5)]
    for d in range(1, len(points)+1):
        def moment(m):
            return S.simplify(sum(weights[j]*points[j]**(-m) for j in range(d)))
        gram = S.Matrix(d+1, d+1, lambda i, j: moment(i-j))
        assert gram.rank() == d
        assert S.simplify(gram[:d, :d].det()) > 0
        coeff = gram[:d, :d].inv()*(-gram[:d, d])
        poly = z**d+sum(coeff[j]*z**j for j in range(d))
        vanish(poly - S.prod(z-w for w in points[:d]))
    # Explicit square with real sign changes on |z|=1.
    x = S.Symbol("x", real=True)
    w = (1+S.I*x)/(1-S.I*x)
    vanish((1-w)**2/(1+w**2) + 2*x**2/(1-x**2))
    # Fourier-coefficient normalization for the Poisson integral in c.
    a = S.Symbol("a", positive=True)
    assert S.integrate(a/(a*a+x*x), (x, -S.oo, S.oo)) == S.pi


def graphs():
    u, th, ls, lss, lsy, lyy, eta, xi = S.symbols('u th ls lss lsy lyy eta xi')
    c = S.cos(th)
    etap = xi/c**2
    xip = (lyy-lsy*S.tan(th))*eta - ls*etap
    vanish(u*ls/c*eta + u*c*etap - u/c*(xi + ls*eta))
    vanish(xip + (lss + lsy*S.tan(th))*eta + ls*etap - (lss+lyy)*eta)
    k, a, b = S.symbols("k a b")
    gen = S.Matrix([[0, 1], [-k, 0]])
    dual = -S.Matrix([[a, b]])*gen
    vanish(dual - S.Matrix([[k*b, -a]]))
    vanish(dual*S.Matrix([eta, xi]) + S.Matrix([[a, b]])*gen*S.Matrix([eta, xi]))


def scalar():
    t, s, v, y, z = S.symbols("t s v y z", real=True)
    G = -S.sin(2*t)/4
    vanish(G.diff(t, 2)+4*G)
    assert G.subs(t, 0) == G.subs(t, S.pi) == 0
    assert G.diff(t).subs(t, 0)+G.diff(t).subs(t, S.pi) == -1
    vanish(G**2-(1-S.cos(4*t))/32)
    assert 32*(1+1+2**2) == 192
    assert S.integrate(-2*G, (t, 0, S.pi/2)) == S.Rational(1, 2)
    # Interval interpolation and the diameter comparison kernel.
    L = (S.sin(2*(t-v))*y + S.sin(2*(v-s))*z) / S.sin(2*(t-s))
    vanish(L.subs(v, s)-y)
    vanish(L.subs(v, t)-z)
    vanish(L.diff(v, 2)+4*L)
    # Zero contribution for a unit spherical Jacobi solution.
    assert S.integrate(S.sin(t), (t, 0, S.pi)) == 2*S.cos(0)
    assert S.integrate(3*S.sin(t)**3, (t, 0, S.pi)) == 4


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rational_recovery()
    circle_atoms()
    graphs()
    scalar()
    print("All symbolic identities passed.")
