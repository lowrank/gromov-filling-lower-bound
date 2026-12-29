"""Ancillary exact calculations for Negative curvature and branching.

These checks cover exponent arithmetic, coordinate formulas and the model
in Section 11. They are independent of the measure and compactness proofs.
"""

from fractions import Fraction as Q
import sympy as s


def zero(expression):
    residual = s.trigsimp(s.simplify(expression))
    if residual != 0:
        raise ArithmeticError(residual)


def exponents():
    growth = Q(1, 16)
    ball = 1 - 2 * growth
    visit = Q(7, 8)
    target = Q(5, 3)
    weight = Q(1, 8)
    assert ball == Q(7, 8)
    assert target < visit + ball == Q(7, 4)
    assert 2 - weight - target == Q(5, 24)
    assert (target - 1 + target) / 2 == Q(7, 6) > 1
    assert 1 + 1 / growth == 17
    # The trace estimate in Corollary 10.1 uses dimension two.
    p = Q(4, 3)
    embedding = 2 * p / (2 - p)
    assert embedding == 4 and 1 / p + 1 / embedding == 1


def strip():
    x, y = s.symbols("x y", real=True)
    l = s.Function("l")(x, y)
    X, Y = l.diff(y), -l.diff(x)
    zero(Y.diff(x) - X.diff(y) + l.diff(x, 2) + l.diff(y, 2))
    u = s.exp(l)
    zero(-(u.diff(x, 2) + u.diff(y, 2)) / u
         + l.diff(x, 2) + l.diff(y, 2) + X**2 + Y**2)
    a, t = s.symbols("a t", positive=True)
    # Flux from one pole across a line at distance a.
    zero(s.atan(t/a).diff(t) - a/(a*a+t*t))


def angular_coordinates():
    q, b, ba, u = s.symbols("q b ba u", real=True)
    v = s.Matrix([s.cos(q), s.sin(q)])
    n = s.Matrix([-s.sin(q), s.cos(q)])
    def label_diff(expr):
        return -expr.diff(q)/b + ba*expr.diff(b)
    for entry in (u*v).applyfunc(label_diff) + u*n/b:
        zero(entry)
    zero(s.Matrix.hstack(u*v, u*n/b).det()-u**2/b)
    zero((u*n/b).applyfunc(label_diff).dot(v/u)-1/b**2)
    z = s.symbols("z", real=True)
    zero(-s.diff(s.cot(z), z) - 1/s.sin(z)**2)


def branching_model():
    y, k = s.symbols("y k", positive=True)
    L = s.symbols("L", positive=True)
    zero(s.log(s.E/y).diff(y)+1/y)
    def derivative(expr):
        return expr.diff(y)-expr.diff(L)/y
    l = y**2*L**k/2
    zero(derivative(derivative(l)) - (L**k - 3*k*L**(k-1)/2
                         + k*(k-1)*L**(k-2)/2))
    # Use u and P with u^2=1+P^2, and P dP/dy = u^2 dl/dy.
    P, ly = s.symbols("P ly", positive=True)
    u2 = 1+P**2
    dx, dy = 1/u2, P/u2
    zero(u2*(dx**2+dy**2)-1)
    zero(dx+P*dy-1)
    zero((u2*dx).diff(P))
    zero((u2*dy).diff(P)*(u2*ly/P)*dy - ly)
    w = s.symbols("w", positive=True)
    zero((w**(1-k/2)/(k/2-1)).diff(w) + w**(-k/2))
    zero(w**(-k/2)*w**(-k/2)*w**k - 1)


if __name__ == "__main__":
    exponents()
    strip()
    angular_coordinates()
    branching_model()
    print("All symbolic identities passed.")
