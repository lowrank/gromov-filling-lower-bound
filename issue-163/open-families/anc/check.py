"""Exact examples and local identities. The analytic proof is in main.tex."""
import sympy as S


def zero(expr):
    assert S.trigsimp(S.cancel(S.together(expr))) == 0, expr


def round_model():
    # Round sphere, X=(cos x,0,sin x), Y=(0,cos y,sin y), D=-Id.
    x, y = S.symbols("x y", real=True)
    z = S.sin(x) * S.sin(y)
    A = S.acos(z)
    R = S.pi - A
    p, q = -A.diff(x), A.diff(y)
    r, s = R.diff(x), -R.diff(y)
    M = S.cos(x) * S.cos(y) / (1-z*z)**S.Rational(3, 2)
    for expr in [A + R - S.pi, p-r, q-s, p.diff(y)-M,
                 q.diff(x)+M, r.diff(y)-M, s.diff(x)+M]:
        zero(expr)
    zero(M**2 * (1-z*z) - (1-p*p)*(1-q*q))


def two_cuts():
    b, t, L, c, d = S.symbols("b t L c d", positive=True)
    j0 = S.sin(b*(L-t))/S.sin(b*L)
    j1 = S.sin(b*t)/S.sin(b*L)
    zero(j0*j1.diff(t)-j1*j0.diff(t)-b/S.sin(b*L))
    zero(j1.diff(t)/j1-j0.diff(t)/j0 -
         b*S.sin(b*L)/(S.sin(b*t)*S.sin(b*(L-t))))
    j = c*j0 + d*j1
    zero(j.diff(t, 2)+b*b*j)
    energy = d*j.diff(t).subs(t, L)-c*j.diff(t).subs(t, 0)
    zero(energy - b*((c*c+d*d)*S.cos(b*L)-2*c*d)/S.sin(b*L))


def section_change():
    x, y = S.symbols("x y")
    a, b, c, d, u, slope, height = S.symbols("a b c d u slope height")
    f, k = a*x+b*y, c*x+d*y
    w = u*k + slope*f

    def exterior(left, right):
        return left.diff(x)*right.diff(y)-left.diff(y)*right.diff(x)

    zero(exterior(f, w)-u*(a*d-b*c))
    p, s = height*y, -height*x
    zero(exterior(x, p)-exterior(y, s))
    zero(exterior(x, p)-height)
    # The rows of the cofactor matrix have zero divergence.
    f, k = S.Function("f")(x, y), S.Function("k")(x, y)
    G = S.Matrix([f, k]).jacobian([x, y])
    C = G.cofactor_matrix()
    for i in [0, 1]:
        zero(C[i, 0].diff(x)+C[i, 1].diff(y))
    assert (G*C.T-G.det()*S.eye(2)).applyfunc(S.simplify) == S.zeros(2)


def strip_flux():
    # T(2r)<=2T(r) and w^2=r T give the normalized angular estimate.
    r, T, p = S.symbols("r T p", positive=True)
    w = S.sqrt(r*T)
    zero((w*w+2*r*T)/(w*T)-3*S.sqrt(r/T))
    zero(p*(1+1-1/p)-(2*p-1))
    # Intersection count with the uniform angle law.
    phi, area = S.symbols("phi area", positive=True)
    zero(S.pi**2 / area * S.integrate(S.sin(phi), (phi, 0, S.pi))
         / S.pi - 2*S.pi/area)


if __name__ == "__main__":
    for test in [round_model, two_cuts, section_change, strip_flux]:
        test()
        print("Passed", test.__name__)
    print("All symbolic identities passed.")
