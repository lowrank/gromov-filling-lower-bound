"""Reproduce the finite calculations in the paper. Python 3, standard library.

All comparisons use integers or rational arithmetic. Vectors in Q(sqrt(5))
are represented using Z[phi], with phi^2 = phi+1. No numerical input.
"""
from itertools import combinations, product, permutations
from collections import Counter
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise SystemExit('Run without -O to enable all the checks.')


class G:
    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, v):
        if isinstance(v, int):
            v = G(v)
        return G(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.a, -self.b)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        if isinstance(v, int):
            v = G(v)
        return G(self.a*v.a + self.b*v.b,
                 self.a*v.b + self.b*v.a + self.b*v.b)

    __rmul__ = __mul__

    def sign(self):
        u, v = 2*self.a + self.b, self.b
        if u*v >= 0:
            return (u+v > 0) - (u+v < 0)
        return (1 if u > 0 else -1)*(1 if u*u > 5*v*v else -1)


def sign(x):
    return x.sign() if isinstance(x, G) else (x > 0)-(x < 0)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[j-2]*b[j-1]-a[j-1]*b[j-2] for j in range(3))


def rot(p):
    return (p[2], p[0], p[1])


phi = G(0, 1)
P = [r((0, 1, e*phi)) for r in (tuple, rot, lambda q: rot(rot(q)))
     for e in (1, -1)]
T = [r((0, phi, e*(phi-1))) for r in (tuple, rot, lambda q: rot(rot(q)))
     for e in (1, -1)] + [(1, i, j) for i, j in product((1, -1), repeat=2)]
V, U, W = (-3, -3, -1), (-3, 7, -12), (1, -3, -2)
assert cross(W, V) == U
marks = [P[i] for i in (1, 3, 5, 0, 4, 2)]


def compare_x(p, q):
    a, b = dot(W, p), dot(W, q)
    assert sign(a)*sign(b) != 0
    return sign(dot(V, p)*b-dot(V, q)*a)*sign(a)*sign(b)


def chart():
    for p, q in combinations(marks, 2):
        assert compare_x(p, q) < 0
    patterns = set()
    for n in P+T:
        pat = tuple(sign(dot(n, z)) for z in P)
        assert all(pat)
        pat = tuple(i*pat[0] for i in pat)
        assert pat not in patterns
        patterns.add(pat)
    assert len(patterns) == 16
    for normals, cuts, positions in [
        (P, ('', '35', '23', '56', '3456', '2345'),
         ('15326', '3425', '421', '54', '3', '')),
        (T, ('23456', '345', '3', '5', '123', '234', '2', '356', '235', '6'),
         ('111321015', '26342425', '4342265', '342245', '33334',
          '0445', '224', '45', '5', ''))]:
        for i, n in enumerate(normals):
            assert sign(dot(U, n))
            hit = ''.join(str(k) for k, p in enumerate(marks, 1)
                          if sign(dot(n, p)*dot(W, p)*dot(U, n)) < 0)
            assert hit == cuts[i]
            actual = ''
            for j in range(i+1, len(normals)):
                q = cross(n, normals[j])
                cmp = [compare_x(p, q) for p in marks]
                assert all(cmp)
                actual += str(cmp.count(-1))
            assert actual == positions[i]
        yield cuts, positions


def near(i, j):
    # T vectors have norm sqrt(3). Absolute inner product is 1 or sqrt(5).
    v = dot(T[i], T[j])
    assert sign((v*v-1)*(v*v-5)) == 0
    return sign(v*v-1) > 0


def distribution():
    (pc, pk), (tc, tk) = chart()
    assert all(sum(near(i, j) for j in range(10) if j != i) == 3
               for i in range(10))
    for e, words, positions, others in [(-1, pc, pk, tc), (1, tc, tk, pc)]:
        counts = Counter()
        for vec in product(range(3), repeat=5):
            if not any(vec) or next(x for x in vec if x) != 1:
                continue
            c, h2, h3, h4, h5 = vec
            h = [None, 0, h2, h3, h4, h5]

            def follow(v, word, k=6):
                for digit in word:
                    j = int(digit)
                    if j <= k:
                        v = h[j]-v
                return v % 3

            h.append((follow(0, '12345')-(1+e)*c) % 3)

            def infinity(v):
                return (e*v+c) % 3

            def transport(v, word):
                return infinity(follow(v, word))

            for v in range(3):
                assert infinity(transport(v, '123456')) == v

            labels = []
            for word in words:
                fixed = [v for v in range(3) if transport(v, word) == v]
                assert len(fixed) == 1
                labels.append([follow(fixed[0], word, k) for k in range(7)])
            identities = 0
            for word in others:
                f = sum(transport(v, word) == v for v in range(3))
                assert f in (0, 3)
                identities += f == 3
            miss = set()
            for i, j in combinations(range(len(words)), 2):
                k = int(positions[i][j-i-1])
                if labels[i][k] != labels[j][k]:
                    miss.add((i, j))
            close = sum(near(i, j) for i, j in miss) if e == 1 else 0
            isolated = any(all(i not in edge for edge in miss)
                           for i in range(len(words)))
            if vec == (1, 0, 0, 0, 0):
                edges = ('12 13 24 35 45' if e == -1 else
                         '01 06 18 23 26 37 45 47 58 02 03 05 08 15 16 27 34 35 36 48 57')
                assert miss == {tuple(map(int, edge)) for edge in edges.split()}
            counts[len(miss), close, isolated, identities] += 1
        assert sum(counts.values()) == 121
        target = ({
            (5, 0, True, 0): 6, (8, 0, False, 6): 15,
            (9, 0, False, 1): 10, (9, 0, False, 4): 15,
            (11, 0, False, 3): 60, (12, 0, False, 4): 15
        } if e == -1 else {
            (21, 9, True, 0): 10, (25, 9, False, 4): 15,
            (30, 0, False, 0): 1, (31, 9, False, 1): 30,
            (32, 12, False, 2): 45, (33, 9, False, 3): 20
        })
        assert counts == target
        print('sign', e, 'with columns misses, near misses, isolated, identities, count')
        for row, value in sorted(counts.items()):
            print(*row, value)


def atan_sum(x, n):
    return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(n))


def cos_sum(x, n):
    return sum((-1)**k * x**(2*k)/factorial(2*k) for k in range(n))


def bounds():
    # Machin's formula and alternating bounds for the cosine.
    lo, hi = F(31415926, 10**7), F(31415927, 10**7)
    assert lo < 16*atan_sum(F(1,5), 8)-4*atan_sum(F(1,239), 3)
    assert hi > 16*atan_sum(F(1,5), 9)-4*atan_sum(F(1,239), 4)
    a, b = F(11071487, 10**7), F(11071488, 10**7)
    assert 5*cos_sum(a, 10)**2 > 1 > 5*cos_sum(b, 11)**2 > 0
    s, t = F(22360679, 10**7), F(22360680, 10**7)
    assert s*s < 5 < t*t
    p, q = F(28624, 10**5), F(28625, 10**5)
    assert p < 5*(3*a-hi)/hi < 5*(3*b-lo)/lo < q
    # Degree-six norm, boundary integral, and spectral bound.
    assert (1+5*(231*F(1,125)-315*F(1,25)+105*F(1,5)-5)/16)/6 == F(11,25)
    assert F(1386, 16*6*125)*32*F(5,16)*F(2,5) == F(231,500)
    assert F(30,2*42)*F(231,500) == F(33,200)
    e6 = F(13*25,11)*F(33,200)**2/lo**2
    assert e6 < F(8151,100000)
    v = F(63,256)**2*q*(1-q)+(F(5,16)**2-F(63,256)**2)*e6
    bt, bp = F(1189,1000), F(1031,1000)
    assert v < F(154,10000) and 1+v/p**2 < bt and 1+v/(1-q)**2 < bp
    # Squared lengths of cell barycentres.
    et = (3*lo/5)**2*((1-2/s)/3)/(2*(3*b-lo))**2
    ep = lo**2/5/(2*(2*hi-5*a))**2
    assert et > F(983,1000)**2 and ep > F(939,1000)**2
    n, f, g = F(917,1000), F(672,1000), F(692,1000)
    for w, m in [(n, et**2*5/9), (f, et**2/9), (g, ep**2/5)]:
        assert 4 > (w*hi)**2*(1-m) > 0
    # Full and reduced cell sets.
    d = [bt-2*(9*n+16*f)/100, bt-60*f/100,
         (90*bt-21*n-30*f)/81, bp-16*g/36, (30*bp-15*g)/25]
    assert max(d) < F(837,1000) < 4*lo/15
    print('Five upper bounds for the normalized squared occupation', *d)
    assert 4*lo > 15*F(837,1000)
    assert F(15,2)*F(11,13) > 2*hi and F(15,2)/F(119,100) > 2*hi
    u, v = hi/72, a/4
    assert u/(1-u*u/2) < F(44,1000) and v+v**3/3 > F(28,100)
    assert F(44,280) < F(3,19) and F(120,19) > 2*hi
    assert 2*hi*(q+(1-q)/3) < F(33,10)
    print('Area > 15/2. All three transfer thresholds exceed 2 pi.')



def determinant(a):
    # Integer Bareiss elimination with row exchanges.
    a = [list(row) for row in a]
    old, eps = 1, 1
    for j in range(len(a)-1):
        k = next((k for k in range(j,len(a)) if a[k][j]), None)
        if k is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            eps = -eps
        for r in range(j+1, len(a)):
            for s in range(j+1, len(a)):
                v, rem = divmod(a[r][s]*a[j][j]-a[j][s]*a[r][j], old)
                assert not rem
                a[r][s] = v
        old = a[j][j]
    return eps*a[-1][-1]


def deformation():
    # Substitute r = sqrt(5) Y. The resultant scales by (sqrt(5))^12.
    # Each determinant has degree at most 6*1 + 2*3 = 12 in t.
    for t in range(13):
        g = [5*(1-18*t), 110*t, -9]
        h = [125-8000*t**3, 0, -1350+4800*t**2, 1100,
             3645-960*t, -5940, 2484]
        matrix = [[0]*i+v+[0]*(8-len(v)-i)
                  for v in (g,h) for i in range(9-len(v))]
        z = -6912*(5*t-1)**2*(484*t*t-49*t+1)**2
        z *= 55660*t**3-22212*t*t+2700*t-135
        assert determinant(matrix) == 5**6*z
    r = F(1,36)
    assert 1-49*r+484*r*r > 0 and 2*484*r < 49 and 49**2 > 4*484
    assert 55660*r**3+22212*r*r+2700*r < 135
    assert 64*r**3 < 1
    # Verify the two stereographic factors D = s^{-3}-s^3.
    # Test D^2*(1-w)^3 = 4*w*(3+w)^2 with w = squared height.
    for e in (1,-1):
        # w=(5+2*e*sqrt(5))/15, D=(27+e*11*sqrt(5))/2
        y = G(-1,2)
        W0, D0 = 5+2*e*y, 27+11*e*y
        assert sign(D0) == 1
        A = 15-W0
        assert sign(D0*D0*A*A*A-16*W0*(45+W0)*(45+W0)) == 0
    print('Stereographic factors and degree-12 resultant identity checked.')


if __name__ == '__main__':
    distribution()
    bounds()
    deformation()
