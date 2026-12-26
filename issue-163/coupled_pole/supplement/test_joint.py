"""Small independent checks of the four-column reduction, using only rationals."""
from fractions import Fraction as Q
import unittest

import check_joint as joint


def inv(A):
    n = len(A)
    x = [[Q(v) for v in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(A)]
    for k in range(n):
        x[k] = [v/x[k][k] for v in x[k]]
        for i in range(n):
            if i != k:
                x[i] = [v-x[i][k]*w for v, w in zip(x[i], x[k])]
    return [r[n:] for r in x]


def columns(A):
    return list(zip(*A))


def product(A, B):
    return [[sum(x*y for x, y in zip(a, b)) for b in columns(B)] for a in A]


def minor(a, b, c):
    return a >= 0 and c >= 0 and a*c >= b*b


class Joint(unittest.TestCase):
    def test_negated_schur(self):
        w = 10**10
        A = [[7, -1, 2], [-1, 9, 1], [2, 1, 6]]
        X = [[1, 0, -2], [2, 3, 1]]
        matrix = [r[:] for r in A] + [r+[0, 0] for r in X]
        U = joint.upper_schur([[w*v for v in r] for r in matrix], 3)
        H = product(product(X, inv(A)), columns(X))
        a, b, c = (Q(U[i][j], w)-H[i][j] for i, j in ((0, 0), (0, 1), (1, 1)))
        self.assertTrue(minor(a, b, c))
        self.assertLess(a+c, Q(1, 10**6))
        with self.assertRaises(ValueError):
            joint.upper_schur([[1], [2, 1]], 2)

    def test_full_mixture(self):
        # Columns 0,1 select primary coordinates. Columns 2,3 give a shift.
        X = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, -1], [0, 0, 0, 1]]
        A = [[12, -3, 2, 1], [-3, 13, 1, -1], [2, 1, 9, 0], [1, -1, 0, 11]]
        B = [[11, -4, 0, 1], [-4, 12, 3, 0], [0, 3, 10, 1], [1, 0, 1, 9]]
        def record(M):
            U = product(product(columns(X), inv(M)), X)
            w = 1
            for r in U:
                for q in r:
                    w *= q.denominator
            return (w, [[int(q*w) for q in r] for r in U])
        result = [record(A), record(B)]
        halves = joint.halves(joint.cubic(*result))
        integral = 0
        for ell, half in enumerate(halves):
            a, b, c, d = joint.controls(half)
            for m in range(17):
                u = Q(m, 16)
                t = (ell+u)/2
                g = (a*(1-u)**3+3*b*u*(1-u)**2+3*c*u*u*(1-u)+d*u**3)/(8*joint.SCALE)
                M = [[(1-t)*v+t*w for v, w in zip(r, s)] for r, s in zip(A, B)]
                H = inv([row[:2] for row in inv(M)[:2]])
                self.assertTrue(minor(H[0][0], H[0][1]-g, H[1][1]))
                if m % 4 == 0:
                    # Five-node closed Newton-Cotes is exact for the integrand.
                    r = (2+5*t)/9
                    integral += r*g*[7, 32, 12, 32, 7][m//4]*Q(5, 18*90)
        self.assertEqual(integral, joint.integrate({"r": [2, 7], "B": 9}, result))

    def test_bad_diagonal(self):
        with self.assertRaises(ValueError):
            joint.controls(([1, 2, -1, 1], [0]*4, [2]*4))


if __name__ == "__main__":
    unittest.main(verbosity=2)
