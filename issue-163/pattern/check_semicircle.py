"""Exact algebra and threshold checks for semicircle_plus.tex.

Use Python 3 with no arguments. The BV and geometric arguments are analytic.
"""
from fractions import Fraction as Q
from itertools import product


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def polygon(g):
    return sum(det(a, b) for a, b in zip(g, g[1:]+g[:1]))/2


def finite(g):
    n = len(g)//2
    w = g[:n]
    u = g[n:]
    eta = [tuple(z/2 for z in sub(g[i], g[i-n])) for i in range(2*n)]
    a = -sum(det(g[i-n], g[i+1-2*n]) for i in range(2*n))/2
    b, c, d, e = w[0], w[-1], u[0], u[-1]
    interior = -sum(det(add(u[j], u[j+1]), sub(w[j+1], w[j]))
                    for j in range(n-1))/2
    seam = det(b, c)+det(sub(b, e), sub(d, c))/2
    assert a == 2*polygon(eta)-polygon(g) == interior+seam
    # Also check the endpoint contribution to the mixed BV formula.
    boundary = det(c, e)-det(b, d)
    boundary += (det(add(c, d), sub(b, e))+det(add(e, b), sub(d, c)))/2
    assert -boundary/2 == seam


def test_areas():
    count = 0
    for n in range(2, 13):
        # The identities are bilinear in the two coordinate lists.
        for i, j in product(range(2*n), repeat=2):
            g = [(Q(k == i), Q(k == j)) for k in range(2*n)]
            finite(g)
            count += 1
    print(count, "polygon and endpoint checks passed.")


def thresholds():
    def atan_part(n, k):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))

    # Machin's identity and alternating remainders.
    lo = 16*atan_part(5, 9+1)-4*atan_part(239, 5)
    hi = 16*atan_part(5, 11)-4*atan_part(239, 4)
    assert lo < hi
    a = Q("6.22445")
    assert lo*(2*lo-a)/4 > Q("0.0461")
    n = 212
    assert lo*(2*lo*(1-Q(1, n))-a)/(n-lo) > Q("0.00043767")
    print("Thresholds passed.")


if __name__ == "__main__":
    test_areas()
    thresholds()
