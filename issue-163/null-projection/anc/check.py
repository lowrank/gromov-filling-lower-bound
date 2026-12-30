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


def odd_test():
    y, g, w, R = S.symbols("y g w R", positive=True)
    I = S.I
    pair = y**2*(1/(w-I*y)-1/(w+I*y))
    zero(pair-pair.subs(w, 0)+2*I*w**2*y/(w**2+y**2))
    zero(pair-pair.subs(w, 0)+2*I*w**2/y-2*I*w**4/(y*(w**2+y**2)))
    zero(y**2/(1+y**2)-g*y**2/(g**2+y**2)
         -(1-g+g**3/(g**2+y**2)-1/(1+y**2)))
    # Use a single pair of opposite imaginary boundary points, with odd weights.
    z, t, a, b, c, d = S.symbols("z t a b c d")
    P = 1+2*(a*z+b*z**2+c*z**3+d*z**4)
    ar = -I*P**2/(1+t**2*P**2)
    leading = ar.subs(t, 0).expand()
    for i, elem in enumerate((1, 4*a, 4*(b+a*a), 4*(c+2*a*b),
                              4*(d+2*a*c+b*b))):
        zero(leading.coeff(z, i)+I*elem)
    zero(ar-leading-I*t**2*P**4/(1+t**2*P**2))
    # Exact scaling in the Mellin integral and the displacement bound.
    eps, alpha = S.symbols("eps alpha", positive=True)
    v = S.symbols("v", positive=True)
    zero(S.powsimp((g*v)**(-eps)*g*g**3/(g*g+(g*v)**2)
                   -g**(2-eps)*v**(-eps)/(1+v**2), force=True))
    zero(S.powsimp(R**(1-alpha)*g**3/(g*g+R**2)
                   -g**(2-alpha)*(g/R)**(1+alpha)/(1+(g/R)**2), force=True))


def normalized_area():
    t = S.symbols("t")
    mean = S.integrate(S.sin(t), (t, 0, S.pi))/S.pi
    zero(S.pi**2*mean-2*S.pi)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for check in (comparison, normal_variation, zero_at_an_endpoint,
                  odd_test, normalized_area):
        check()
        print(check.__name__, "passed")
    print("All symbolic identities passed.")
