"""Finite exact tests for the matrix, covariance and clipping formulas.

Python 3 standard library only. These examples check algebra and conventions.
They do not certify the geometric comparison or an improved area bound.
"""
from itertools import product

J = (0, -1, 1, 0)


def transpose(a):
    return a[0], a[2], a[1], a[3]


def adjugate(a):
    return a[3], -a[1], -a[2], a[0]


def multiply(a, b):
    p, q, r, s = a
    v, w, x, y = b
    return (p*v+q*x, p*w+q*y, r*v+s*x, r*w+s*y)


def determinant(a):
    return a[0]*a[3]-a[1]*a[2]


def hs_squared(a):
    return sum(x*x for x in a)


def minus(a, b):
    return tuple(p-q for p, q in zip(a, b))


def check_matrices():
    count = 0
    mats = list(product((-1, 0, 1), repeat=4))
    for a, b in product(mats, repeat=2):
        c = multiply(multiply(transpose(a), J), b)
        rotated = multiply(multiply(adjugate(a), J), transpose(adjugate(b)))
        assert rotated == tuple(-v for v in multiply(multiply(J, c), J))
        if a == b:
            assert c == tuple(determinant(a)*v for v in J)
        # Cauchy--Binet for the differential of the difference.
        gram_a = multiply(a, transpose(a))
        gram_b = multiply(b, transpose(b))
        gram = tuple(v+w for v, w in zip(gram_a, gram_b))
        assert determinant(gram) == determinant(a)**2+determinant(b)**2+hs_squared(c)
        # Operator norm >= HS^2 / (HS(A) HS(B)).
        # Compare squares using the exact discriminant of C^T C.
        t, d = hs_squared(c), determinant(c)
        r = hs_squared(a)*hs_squared(b)
        disc = t*t - 4*d*d
        assert disc >= 0
        lhs = 2*t*t-r*t
        assert lhs <= 0 or lhs*lhs <= r*r*disc
        count += 1
    return count


def clip(v):
    return min(1, max(0, v))


def check_integer_fibers():
    count = 0
    for n in range(1, 14, 2):
        # Two-label restrictions. Any skew kernel identity is entrywise.
        rows = [(3*j-j*j, 4+j, j*j*j-5, 1-2*j*j) for j in range(n)]
        for signs in product((-1, 1), repeat=n):
            if sum(signs) != 1:
                continue
            aggregate = tuple(sum(s*a[i] for a, s in zip(rows, signs)) for i in range(4))
            p = sum(s*determinant(a) for s, a in zip(signs, rows))
            r = sum(signs[i]*signs[j]*determinant(minus(rows[i], rows[j]))
                    for i in range(n) for j in range(i))
            assert determinant(aggregate) == p-r
            # Rows are ordered by decreasing label value.
            m, retained = 0, []
            values = [5*n-7*i for i in range(n)]
            layer = min(values)
            for j, s in enumerate(signs):
                r = clip(m+s)-clip(m)
                if r:
                    assert r == s and {m, m+s} == {0, 1}
                    retained.append(j)
                m += s
                if j+1 < n:
                    layer += clip(m)*(values[j]-values[j+1])
            assert sum(signs[j] for j in retained) == 1
            assert layer == sum(signs[j]*values[j] for j in retained)
            if n == 3:
                assert len(retained) == (3 if signs[1] == -1 else 1)
            count += 1
    return count


if __name__ == "__main__":
    print("matrix pairs", check_matrices())
    print("integer fibers", check_integer_fibers())
    print("finite algebra tests passed")
