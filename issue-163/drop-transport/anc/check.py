"""Rational examples for Section 8 of Radial transport of boundary drops.

The input heights are f(pi * i / n) / pi for 0 <= i < n, with affine
interpolation and antiperiodic extension. All prices and heights are exact.
Run with Python 3. No nonstandard packages, external files or network needed.
"""
from fractions import Fraction as Q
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
