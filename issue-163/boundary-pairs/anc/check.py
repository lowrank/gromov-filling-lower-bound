"""Rational examples for Sections 8 and 11 of Separate collapses and changes of minimizing paths.

The input heights are f(pi * i / n) / pi for 0 <= i < n, with affine
interpolation and antiperiodic extension. All prices and heights are exact.
The constants in the two-visit estimate use rational one-sided bounds.
Run with Python 3.8 or later. No nonstandard packages, external files or network needed.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations


def coefficients(heights):
    """Return the lines (normalized intercept, interval length / pi)."""
    u = tuple(map(Q, heights))
    n = len(u)
    if n == 0:
        raise ValueError("At least one height is needed")
    u += tuple(-h for h in u)
    if any(abs(u[i] - u[i - 1]) * n > 1 for i in range(2 * n)):
        raise ValueError("The profile must be 1-Lipschitz")
    return [(max(u[i] - u[(i + k) % (2 * n)] for i in range(2 * n)), Q(k, n))
            for k in range(n + 1)]


def drop(lines, p):
    """Compute t_p including the affine extension for negative p."""
    return max(y - l * p for y, l in lines)


def knots(lines):
    cuts = {Q(0), Q(1)}
    for (a, l), (b, m) in combinations(lines, 2):
        p = (a - b) / (l - m)
        if 0 < p < 1 and a - l * p == drop(lines, p):
            cuts.add(p)
    return sorted(cuts)


def mean_drop(lines):
    prices = knots(lines)
    return sum((b - a) * (drop(lines, a) + drop(lines, b))
               for a, b in zip(prices, prices[1:]))


def vertices(lines, q):
    # Each equality is A*s + B*p = C. Include the triangle boundary.
    edges = {(1, 0, Q(0)), (1, -1, Q(0)), (0, 1, q)}
    for k in knots(lines):
        # s-d, s, s+d, p and p+d equal to a price knot.
        edges.update([(4, 1, 4*k + q), (1, 0, k), (4, -1, 4*k - q),
                      (0, 1, k), (0, 3, 4*k - q)])
    for (a, b, c), (u, v, w) in combinations(sorted(edges), 2):
        det = a*v - b*u
        if det:
            s = (c*v - b*w) / det
            p = (a*w - c*u) / det
            if 0 <= s <= p <= q:
                yield s, p


def defect(lines, q):
    """Return the finite-difference defect divided by pi at a fixed cutoff."""
    q = Q(q)
    if not 0 <= q <= 1:
        raise ValueError("The cutoff is outside [0,1]")
    if not q:
        return drop(lines, 0)

    def t(p):
        return drop(lines, p)

    def objective(s, p):
        d = (q - p) / 4
        return (2 * (t(s-d) - 2*t(s) + t(s+d))
                - t(p) + t(p+d) + d*d/q)

    return t(q) + max(objective(s, p) for s, p in vertices(lines, q))


def arctan_bounds(x, n=10):
    """Alternating series at a rational 0 < x < 1, with n even."""
    assert 0 < x < 1 and n > 0 and n % 2 == 0
    lo = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + x**(2*n+1)/(2*n+1)


def sqrt_upper(x, precision=10**8):
    n = isqrt((x.numerator * precision**2)//x.denominator)
    upper = Q(n+1, precision)
    assert upper**2 >= x
    return upper


def check_ellipse():
    """Verify the genus-two example using only integer and rational arithmetic."""
    a, b = arctan_bounds(Q(1, 5))
    c, d = arctan_bounds(Q(1, 239))
    # Machin's formula for pi.
    pi_l, pi_h = 16*a-4*d, 16*b-4*c
    assert Q(314159, 100000) < pi_l < pi_h < Q(314160, 100000)
    u, v = Q(1, 2), Q(1, 4)
    m2 = (u*u+v*v)/2
    m4 = (3*u**4+2*(u*v)**2+3*v**4)/8
    assert m2 == Q(5, 32) and m4 == Q(59, 2048)
    bound = 6/pi_l*(sqrt_upper(m2)+(4*pi_h/3-4)*sqrt_upper(m2*m4))
    assert bound < Q(39, 50)
    print("Elliptic rim, integrated to maximum repair cost ratio < 39/50.")


def check_two_visits():
    """Audit the arithmetic in Theorem 11.6, Corollary 11.7 and Theorem 11.10."""
    pi_hi = Q(314160, 100000)  # enclosed by check_ellipse
    rho = Q(1, 10**5)
    sqrt2 = sqrt_upper(Q(2))
    # Small circle length, placement of both ends, and middle length.
    assert 2*sqrt_upper(pi_hi) < 4
    assert pi_hi/8 + 4*sqrt_upper(rho) < Q(5, 12)
    assert Q(2, 80) < Q(1, 32)
    assert 32*sqrt2*rho < Q(1, 80)
    assert Q(3, 4) - Q(5, 12) == Q(1, 3)
    # Use cos(x) >= 1 - x^2/2 and |psi| <= (1/2)/80.
    assert (1-Q(1, 2*160**2))/(4*pi_hi) > Q(1, 16)
    mass = Q(1, 40*80*16)
    assert mass == Q(1, 51200) and mass/3 > rho/2
    # Closest-pair annulus bound on the auxiliary sphere.
    assert Q(11, 24) > Q(37, 100) == (Q(1, 2)**2 + Q(7, 10)**2)/2
    assert 2*pi_hi*Q(7, 10) < 5 and 7*sqrt_upper(2*pi_hi) < 18
    lifted = 10*sqrt_upper(Q(10**5))+18
    assert lifted < 4000 and 2*sqrt2*lifted < 10**4
    assert 8*pi_hi*400000 + 4 < 4000**2
    assert (2*4000)**2 < 10**8
    print("Two-visit, lifting and large-area inequalities passed for 10^-8.")


def check():
    for r in [Q(0), Q(1, 7), Q(2, 3), Q(1)]:
        tent = coefficients([r/2])
        assert mean_drop(tent) == r*r
        assert defect(tent, r) == 0
    three = coefficients([Q(1, 6), -Q(1, 6), Q(1, 6)])
    assert knots(three) == [0, 1]
    assert mean_drop(three) == Q(1, 3)
    assert defect(three, 1) == Q(5, 16)
    separated = coefficients([Q(5, 16), Q(1, 16), 0, -Q(1, 16)])
    assert knots(separated) == [0, Q(1, 2), 1]
    assert [drop(separated, p) for p in knots(separated)] == [Q(5, 8), Q(1, 8), 0]
    assert mean_drop(separated) == Q(7, 16)
    # Test the stated cost at some prices above the length jump.
    for n in range(2, 21):
        p = Q(n, n+1)
        assert defect(separated, 1) >= drop(separated, p)/4 + (1-p)**2/16
    print("Tents including the zero profile passed.")
    for name, lines in [("Three repeated tents", three), ("Two steep intervals", separated)]:
        print(name, "P =", mean_drop(lines), "defect/pi at q = 1 is", defect(lines, 1))


if __name__ == "__main__":
    check()
    check_ellipse()
    check_two_visits()
