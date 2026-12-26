"""Finite auxiliary checks for blocks.tex. Uses the standard library."""
from fractions import Fraction as Q
from itertools import permutations


def broken(order):
    n = len(order)
    a = [order[(j+1) % n] for j in range(n)]
    pos = [0]*n
    for i, x in enumerate(order):
        pos[x] = i
    p = [pos[(k-1) % n] for k in a]
    seen = set()
    cycles = []
    for i in range(n):
        if i in seen:
            continue
        count = 0
        while i not in seen:
            seen.add(i)
            count += 1
            i = p[i]
        cycles.append(count)
    h2 = sum(c-1 for c in cycles)
    k = sum(c for c in cycles if c > 1)
    assert h2 % 2 == 0 and k <= 2*h2
    return k, h2//2


def orders():
    for k in (2, 3, 4):
        irreducible = []
        for tail in permutations(range(1, k)):
            r = (0,) + tail
            if broken(r)[0] == k:
                irreducible.append(r)
        assert irreducible == ([] if k == 2 else [tuple((-i) % k for i in range(k))])
    for m in (1, 2, 3, 17):
        r = [(3*i % 5)*(2*m)+j for i in range(5) for j in range(2*m)]
        assert broken(r) == (5, 2)
    print("Block orders passed.")


def determinant_tests():
    # All directions are exact rational points of the unit circle.
    points = [(5, 0), (3, 4), (0, 5), (-4, 3),
              (-5, 0), (-3, -4), (0, -5), (4, -3)]
    assert all(x*x+y*y == 25 for x, y in points)
    count = 0
    for tail in permutations(range(1, 8)):
        r = (0,)+tail
        k, h = broken(r)
        if k > 4:
            continue
        total = 0
        for j in range(8):
            x, y = points[r[(j+1) % 8]]
            a, b = points[r[(j+4) % 8]]
            total += x*b-y*a
        assert Q(total, 50) < Q(314159, 100000)
        count += 1
    print(count, "rational determinant checks passed.")


def constants():
    def atan(n, k):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))
    # Machin's identity with alternating remainders.
    lo = 16*atan(5, 10)-4*atan(239, 5)
    hi = 16*atan(5, 11)-4*atan(239, 4)
    assert Q("3.14159") < lo < hi < Q(22, 7)
    assert (lo*(2*lo-Q("6.22445"))-2*hi**2/212)/(212-lo) > Q("0.00043767")
    for c in (Q(1, 48), Q(3, 64)):
        assert c - hi**2/24576 > Q(1, 12288)
    print("Scalar bounds passed.")


if __name__ == "__main__":
    orders()
    determinant_tests()
    constants()
