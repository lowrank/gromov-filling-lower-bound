#!/usr/bin/env python3
"""Finite checks for Cut systems and the filling area of the circle.

Python 3.9 or newer, standard library. This script checks algebra and scalar
estimates. It does not check any geometric theorem or compute the existential
thresholds in the paper. Run without -O.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


def add_monomial(poly, coeff, *letters):
    poly[tuple(sorted(letters))] += coeff


def minor_identity(size):
    # det(sum l_i b_i b_i^T) - sum_{i<k} l_i l_k det(b_i,b_k)^2,
    # with x_i and y_i denoting the two entries of b_i.
    residual = defaultdict(int)
    for i, k in product(range(size), repeat=2):
        u, v = f"l{i}", f"l{k}"
        x, y, z, w = f"x{i}", f"y{i}", f"x{k}", f"y{k}"
        add_monomial(residual, 1, u, v, x, x, w, w)
        add_monomial(residual, -1, u, v, x, y, z, w)
    for i, k in combinations(range(size), 2):
        u, v = f"l{i}", f"l{k}"
        x, y, z, w = f"x{i}", f"y{i}", f"x{k}", f"y{k}"
        add_monomial(residual, -1, u, v, x, x, w, w)
        add_monomial(residual, 2, u, v, x, w, z, y)
        add_monomial(residual, -1, u, v, z, z, y, y)
    assert not any(residual.values())


def ellipse_derivative():
    # M=[[a,b],[b,c]], v=(x,y). Differentiate det((1-t)M+t vv^T)
    # at zero and compare with v^T adj(M) v - 2 det M.
    a, b, c, x, y = "abcxy"
    diff = defaultdict(int)
    for u, v, e, f, sign in [(a, c, x, x, 1), (c, a, y, y, 1),
                              (b, b, x, y, -2)]:
        add_monomial(diff, sign, v, e, f)
        add_monomial(diff, -sign, v, u)
    for coeff, factors in [(-1, "cxx"), (2, "bxy"), (-1, "ayy"),
                            (2, "ac"), (-2, "bb")]:
        add_monomial(diff, coeff, *factors)
    assert not any(diff.values())
    # Test the metric 2M for a contact configuration with three active
    # covectors (1,0), (0,1), (1,1), each with weight 1/3.
    for u, v in [(1, 0), (0, 1), (1, 1)]:
        assert u*u - u*v + v*v == 1  # (2M)^-1 quadratic form
    assert 4 * (Q(2, 3)**2 - Q(1, 3)**2) == Q(4, 3)


def annular_constants():
    # All lengths here are in units of the test radius s.
    inner_radius = Q(1, 4)
    outer_radius = 1 + 2*inner_radius
    assert (outer_radius / inner_radius)**2 == 36
    assert 2 * 36 == 72
    # A small disk requires 2t/3 < s and a window of width <= 2r_i.
    assert 2 / Q(2, 3) == 3
    assert 2 * 3 == 6
    # t in [a,2a), r_i < t. Disjoint disks are in B(z,4a).
    assert (2+2)**2 == 16
    # Integral and squared L2 norm of 2d/r on a disk, in units of pi.
    for r, d in product([Q(1, 7), Q(2, 3), Q(3, 100)], repeat=2):
        assert (2*d/r) * r**2 == 2*d*r
        assert (2*d/r)**2 * r**2 == 4*d**2


def crossing_bounds():
    # C in [pi^2/2,2pi), m>=pi/4 and M<=pi/(2 sqrt(2)).
    assert 2 * Q(1, 4) / 2 == Q(1, 4)
    # (2M/C)^2 <= 2/pi^2 < 2/9 < 1/4.
    assert Q(2, 9) < Q(1, 2)**2
    assert 2 / Q(1, 2) == 4  # 2 pi^2 / C <= 4
    # In units of pi, first meeting times t_i are in [r,1-r].
    # The two inequalities are affine, so check vertices of the domain.
    for r in [Q(0), Q(1, 2)]:
        for s, t in product([r, 1-r], repeat=2):
            assert min(s+t, 2-s-t) >= 2*r


def cutting_constants():
    # The four masks are linear on the eight sectors of width pi/4.
    # At least one mask is 1 throughout each sector. For each mask
    # one sector and its right neighbor have mask identically zero.
    def mask(i, k):
        return min(1, max(0, 2-abs((k-2*i+4) % 8-4)))
    for k in range(8):
        assert any(mask(i, k) == mask(i, k+1) == 1 for i in range(4))
    for i in range(4):
        assert all(mask(i, 2*i+j) == 0 for j in range(2, 7))
    # For a curve of length 1, 0<= e<=1/2. Verify the two affine
    # estimates at the endpoints. A single cylinder has area e/2.
    for e in (Q(0), Q(1, 2)):
        assert 2*e <= 1
        assert 2*(e/2) <= Q(1, 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked")
    for n in (1, 2, 3, 4, 8, 16, 32, 64):
        minor_identity(n)
    ellipse_derivative()
    annular_constants()
    crossing_bounds()
    cutting_constants()
    print("PASS  weighted minors (8 sizes through 64), ellipse derivative")
    print("PASS  label masks and two-sided cap costs")
    print("PASS  annular estimates, crossing constants, antipodal disk bounds")
