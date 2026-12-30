"""Symbolic checks for the local formulas of the paper. Run with assertions on."""

import sympy as S


def zero(expr):
    ans = S.trigsimp(S.cancel(S.together(expr)))
    assert ans == 0, ans


def comparison():
    b, t, L, c, d = S.symbols("b t L c d", positive=True)
    h = S.sin(b*(L-t))/S.sin(b*L)
    k = S.sin(b*t)/S.sin(b*L)
    j = c*h + d*k
    zero(j.subs(t, 0)-c)
    zero(j.subs(t, L)-d)
    zero(j.diff(t, 2)+b*b*j)
    zero(h*k.diff(t)-k*h.diff(t)-b/S.sin(b*L))
    form = d*j.diff(t).subs(t, L)-c*j.diff(t).subs(t, 0)
    zero(form - b*((c*c+d*d)*S.cos(b*L)-2*c*d)/S.sin(b*L))


def normal_variation():
    # Total derivatives in the horizontal graph parameter.
    s = S.symbols("s")
    u, th, f, w, h = [S.Function(name)(s) for name in ("u", "th", "f", "w", "h")]
    l_s, l_y, lap = S.symbols("l_s l_y lap")
    rules = {u.diff(s): u*(l_s+l_y*S.tan(th)),
             th.diff(s): l_y-l_s*S.tan(th),
             f.diff(s): (w-l_s*f)/S.cos(th)**2, w.diff(s): lap*f}

    def physical(v):
        return S.trigsimp(S.cos(th)/u * v.diff(s).xreplace(rules))

    j = u*S.cos(th)*f
    zero(physical(j)-w)
    zero(physical(w)-lap*j/u**2)
    zero((h/j).diff(s)-(j*h.diff(s)-h*j.diff(s))/j**2)


def zero_at_an_endpoint():
    # A scalar ODE on (0,pi). No metric realization is asserted.
    t = S.symbols("t", real=True)
    cot = S.cos(t)/S.sin(t)
    j = S.sin(t)**2
    potential = 2-2*cot**2
    primitive = -cot-cot**3/3
    v = j*primitive
    for endpoint in (0, S.pi):
        zero(j.subs(t, endpoint))
        zero(j.diff(t).subs(t, endpoint))
    zero(primitive.diff(t)-1/j**2)
    zero(j.diff(t, 2)+potential*j)
    zero(v.diff(t, 2)+potential*v)
    zero(j*v.diff(t)-v*j.diff(t)-1)


def normalized_area():
    t = S.symbols("t")
    mean = S.integrate(S.sin(t), (t, 0, S.pi))/S.pi
    zero(S.pi**2*mean-2*S.pi)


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


def moving_endpoint():
    th, u, tangent, normal, J, W, ls, b = S.symbols(
        "theta u tangent normal J W l_s b", real=True)
    # On a vertical section D2 h=u(sin(theta)Gh+cos(theta)Th).
    htheta = -b
    hy = u*(S.sin(th)*tangent+S.cos(th)*normal)+ls*htheta
    j = u*S.cos(th)*J
    dh = (hy*J+htheta*(W-ls*J)).subs(tangent, 0)
    zero(dh-(j*normal-W*b))
    t = S.symbols("t", real=True)
    j, b = (S.Function(f)(t) for f in ("j", "b"))
    curv = S.Function("k")(t)
    wr = j*b.diff(t)-b*j.diff(t)
    zero((j/b).diff(t)+wr/b**2)
    zero(wr.diff(t).subs({j.diff(t, 2): -curv*j, b.diff(t, 2): -curv*b}))
    # A variation with zero initial derivative and a singular positive field.
    # On (0,pi/2) the Wronskian is negative.
    j = S.sin(t)**2
    c = S.cos(t)/S.sin(t)
    b = j*(c+c**3/3+4)
    zero(j*b.diff(t)-b*j.diff(t)+1)
    zero(b.diff(t, 2)+(2-2*c**2)*b)


def section_transport():
    t, x, y = S.symbols("theta x y")
    n = S.Matrix([-S.sin(t), S.cos(t)])
    v = S.Matrix([S.cos(t), S.sin(t)])
    grad = S.Matrix([x, y])
    zero(-n.dot(grad).diff(t)-v.dot(grad))
    # At a corner the outgoing minus incoming height momentum is -E_v.
    q, r, eps = S.symbols("q r eps")
    zero(eps*(r-q)+eps*(q-r))


def phase_spacing():
    # Exact finite examples of the circle and the bracketing rule.
    from itertools import combinations
    from fractions import Fraction as F
    for n in range(3, 14):
        for m in range(1, n+1):
            for S0 in combinations(range(n), m):
                gap = max(b-a for a, b in zip(S0, S0[1:]+(n+S0[0],)))
                if 2*gap >= n:
                    continue
                diameter = max(min(abs(a-b), n-abs(a-b)) for a in S0 for b in S0)
                assert 3*diameter >= n
                visits = [j+k*n for k in range(-3, 4) for j in S0]
                delta = F(n-2*gap, 5)
                for cut in (0, F(1, 2)):
                    s = max(v for v in visits if v <= cut)
                    t = min(v for v in visits if v >= cut)
                    assert 2*min(cut-s, t-cut) <= gap
                    assert t-s <= gap
                    if t-s < delta:
                        s = max(v for v in visits if v <= s-delta)
                    assert delta <= t-s <= gap+2*delta < F(n, 2)
    for u in range(1, 100):
        b = 1+F(u, 100)
        threshold = 1-1/b
        assert 0 < threshold/2 < F(1, 4)
        assert 1-2*threshold == 2/b-1 > 0


def complementary_index():
    t, L, a = S.symbols("t L a", positive=True)
    v = S.sin(S.pi*t/L)
    zero(v.diff(t, 2)+(S.pi/L)**2*v)
    zero(1/(1/t+1/(L-t))-t*(L-t)/L)
    zero(S.integrate(t*(L-t)/L, (t, 0, L))-L**2/6)
    # Index of the piecewise sine through middle displacement z.
    z, w = S.symbols("z w")
    e = ((z**2+w**2)*S.cos(a*t)-2*w*z)*a/S.sin(a*t)
    e += a*z**2*S.cos(a*(L-t))/S.sin(a*(L-t))
    zero(e.diff(z).subs(z, w*S.sin(a*(L-t))/S.sin(a*L)))
    zero(e.diff(z, 2)-2*a*S.sin(a*L)/(S.sin(a*t)*S.sin(a*(L-t))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for check in (comparison, normal_variation, zero_at_an_endpoint,
                  moving_endpoint, section_transport, phase_spacing,
                  complementary_index, rational_recovery, normalized_area):
        check()
        print(check.__name__, "passed")
    print("All symbolic identities passed.")
