"""Exact scalar checks and round examples for the triple comparison.

Run with Python 3 and SymPy 1.13.3. No numerical tolerances are used.
The limiting, metric and topological arguments are in triangles.pdf.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb

import sympy as sp


def zero(expression):
    difference = sp.factor(expression)
    if difference != 0:
        raise AssertionError(difference)


def scalar_checks():
    h, s, a, m, u, r, b, eps = sp.symbols("h s a m u r b eps", positive=True)
    predicted, both, missed = sp.symbols("predicted both missed")
    t = sp.symbols("t", nonnegative=True)
    # Spherical potential and the conditional inverse-sine normalization.
    zero(sp.integrate(sp.sqrt(1 - t**2), (t, 0, 1)) - sp.pi / 4)
    C = sp.symbols("C", positive=True)
    zero(sp.pi**2 / (2*C) - (sp.pi/4) * (2*sp.pi/C))
    # Signed expansion. The true integral off N x N is 2 m s - both.
    # The predicted integral there is 2 m s. On N x N remove 'missed'.
    energy = h**2 * (s/h) - predicted - 2*(h-1)*s
    restricted = (s - (2*m*s - both)) - (predicted - 2*m*s - missed)
    zero(restricted - (s*(h-1) + energy + both + missed))
    # Tail estimates, at N <= 2h/a and N <= 2h^2/u respectively.
    zero((a/2)**2/(2*sp.sqrt(2*h/a)) - a**sp.Rational(5, 2)/(8*sp.sqrt(2*h)))
    zero((u/2)/(2*sp.sqrt(2*h**2/u)) - u**sp.Rational(3, 2)/(4*sp.sqrt(2)*h))
    # Mass removed in the last two union bounds, with s <= 1.
    zero(6*(eps/48) - eps/8)
    zero(6*(sp.pi*b**2*eps/48)/(sp.pi*b**2) - eps/8)
    # The Jacobian bound is below two even at a norm error of 1/10.
    assert Q(3, 2)/Q(9, 10)**2 < 2
    # Local equilateral triangle. c is cos(length/radius), d is cos(length).
    c, d = sp.symbols("c d")
    z = c/(1+c)
    prediction = -z**2 + (1-z**2)*d
    zero(prediction-z - (1-z**2)*(d-c))
    z0 = sp.Rational(1, 2)
    zero((2*z0)*(1-z0**2)/(4*sp.sqrt(1-z0**2)) - sp.sqrt(3)/8)
    print("Spherical potential, signed formula, tail constants and local signs verified.")


def tails():
    n = sp.symbols("n", positive=True, integer=True)
    # tau_{n+1}/tau_n from the central binomial coefficient.
    ratio = (2*n + 2)*(2*n + 1)/(4*(n + 1)**2)
    zero(1 - ratio - ratio/(2*n + 1))
    zero(ratio**2 - n/(n + 1) - 1/(4*(n + 1)**2))
    # Direct finite cross-check against the binomial series of sqrt(1-z).
    tau, coeff, total = Q(1), Q(1, 2), Q(0)
    for k in range(1, 1025):
        new = Q(comb(2*k, k), 4**k)
        assert tau - new == coeff == new/(2*k - 1)
        assert 4*k*new**2 >= 1
        total += coeff
        assert total + new == 1
        coeff *= Q(2*k - 1, 2*k + 2)
        tau = new
    print("Tail recurrence, all-index induction step and 1024 coefficients verified.")


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def cross(v, w):
    return tuple(v[i]*w[j] - v[j]*w[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def squared_sine(v, w):
    return 1 - Q(dot(v, w)**2, dot(v, v)*dot(w, w))


def round_examples():
    # The rational unit vector i is the pole. Let e be an equatorial
    # point, d = i cross e the positive tangent there. For the crossing
    # line with normal v a tangent is v cross e. Coordinates of this
    # tangent along d and i are proportional to cos(theta), sin(theta).
    # The normal from the paper becomes -sin(theta)*d + cos(theta)*i.
    def develop(i, v, e):
        d, tangent = cross(i, e), cross(v, e)
        c, s = dot(tangent, d), dot(tangent, i)
        return tuple(c*x - s*y for x, y in zip(i, d))

    poles = [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
    for a, b in ((1, 2), (-3, 1), (3, 5), (2, -3), (4, 1), (2, 2)):
        z = 1 + a*a + b*b
        poles.append((Q(2*a, z), Q(2*b, z), Q(2-z, z)))
    assert all(dot(i, i) == 1 for i in poles)
    assert all(squared_sine(i, j) > 0 for i, j in combinations(poles, 2))
    count = 0
    for i, j, k in permutations(poles, 3):
        v, w = (develop(i, x, cross(i, x)) for x in (j, k))
        # e need not be normalized. Both summands scale by |e|^2.
        assert squared_sine(v, j) == squared_sine(w, k) == 0
        assert squared_sine(v, w) == squared_sine(j, k)
        # Antipodal change of the parameter representative.
        assert v == develop(i, j, cross(j, i))
        count += 1
    print(count, "ordered triples of round lines verified exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to enable the checks.")
    scalar_checks()
    tails()
    round_examples()
