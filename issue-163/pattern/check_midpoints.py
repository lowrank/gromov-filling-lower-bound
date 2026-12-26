"""Exact checks of the chord identities, paired path identity and scalar bounds.

The proofs of the measure and geometric assertions are in midpoints.tex.
Run with standard Python 3, with no arguments.
"""
from fractions import Fraction as Q
from itertools import product


def trig(t):
    """Return sine and cosine for t = tangent of the half angle."""
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def chords():
    # After tangent substitutions the identities are polynomials of degree
    # at most eight in each variable on clearing common denominators.
    tests = [Q(i, 12) for i in range(1, 12)]
    for u, v, w in product(tests, repeat=3):
        x, c = trig(u)
        y, b = trig(v)
        sine, cosine = trig(w)
        sd, cd = y*c-b*x, b*c+x*y
        cp = b*c-x*y
        assert sd**2+cd**2 == 1
        assert y*cd-x == b*sd
        assert y-x*cd == c*sd
        assert x*x + y*y - 2*x*y*cd == sd**2
        assert 2*b*c*sd == (cd+cp)*sd
        assert c*(y*cosine-x)+b*(y-x*cosine) == sd*(cosine+cp)
    print("Chord identities passed.")


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def polygons():
    # Use unnormalized sums and differences, so u and v here are twice
    # the quantities in the note. Check every legal path on eight labels.
    def walk(i, j, total):
        if i == j:
            assert total == 2*area
            return 1
        count = 0
        u, v = sub(g[i], g[j]), add(g[i], g[j])
        for di, dj in ((1, 0), (0, 1), (1, 1)):
            if i+di > j-dj:
                continue
            u1, v1 = sub(g[i+di], g[j-dj]), add(g[i+di], g[j-dj])
            count += walk(i+di, j-dj, total+det(add(u, u1), sub(v1, v)))
        return count

    cases = 0
    for a, b in product(range(4), repeat=2):
        # Basis tests suffice since the identity is bilinear in the
        # horizontal and vertical coordinates.
        half = [(int(j == a), int(j == b)) for j in range(4)]
        g = (half + [(-x, -y) for x, y in half])*2
        area = sum(det(g[j], g[j+1]) for j in range(4))
        for start in range(8):
            cases += walk(start, start+4, 0)
    print(cases, "paired path checks passed.")


def constants():
    # 3.14159 < pi < 22/7 follows, for example, from Machin's identity.
    def atan_part(n, k):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))

    lower = 16*atan_part(5, 8)-4*atan_part(239, 3)
    upper = 16*atan_part(5, 9)-4*atan_part(239, 4)
    assert Q(314159, 100000) < lower < upper < Q(22, 7)
    assert lower*(2*lower-Q("6.22445"))/4 > Q("0.0461")
    mu = Q(1, 10)
    assert upper*mu/2+2*mu*(1+mu/4+mu/4+upper/32) < 1
    assert (1-mu/8)**2*(1-mu/4) > Q(1, 8)
    # P/m²=2 times integral of s(1-s)(1+gs).
    assert 2*(Q(1, 2)-Q(1, 3)) == Q(1, 3)
    assert 2*(Q(1, 3)-Q(1, 4)) == Q(1, 6)
    # Integrals of sin²(t) and sin²(v)cos²(v) are pi and pi/8.
    assert Q(2, 9)*Q(1, 8) == Q(1, 36)
    print("Constants passed.")


if __name__ == "__main__":
    chords()
    polygons()
    constants()
