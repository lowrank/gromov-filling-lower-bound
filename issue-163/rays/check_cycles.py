"""Exact scalar checks and exhaustive small checks for the cycle comparison.

Requires Python 3.10 or later. The geometric estimates are proved in cycles.tex.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import lcm


def check(condition):
    if not condition:
        raise ValueError("failed cycle check")


def atan(z, count):
    return sum(Q((-1) ** j, (2 * j + 1) * z ** (2 * j + 1)) for j in range(count))


def scalars():
    pi_lower = 16 * atan(5, 14) - 4 * atan(239, 13)
    area = Q(622441, 10**5)
    check(3 * pi_lower * (2 * pi_lower - area) / 4 > Q(13848, 10**5))
    check(area - Q(6224408145006, 10**12) == Q(1854994, 10**12))
    # T = 3 sqrt(3) / 4, the triangle bound. Check 5/4 < T < 4/3.
    check(Q(5, 4) ** 2 < Q(27, 16) < Q(4, 3) ** 2)


def cycle_list(perm):
    seen = set()
    for i in range(len(perm)):
        if i in seen:
            continue
        c = []
        while i not in seen:
            seen.add(i)
            c.append(i)
            i = perm[i]
        yield c


def verify_size(n):
    # Angular order of rational circle points from increasing tangent half angles.
    params = [2 * i + 1 - n for i in range(n)]
    base = lcm(*(4 + t * t for t in params))
    points = [((4 - t * t) * (base // (4 + t * t)), 4 * t * (base // (4 + t * t)))
              for t in params]
    check(all(x*x + y*y == base**2 for x, y in points))
    det = [[x*v - y*u for u, v in points] for x, y in points]
    succ = [(i + 1) % n for i in range(n)]
    area2 = sum(det[i][succ[i]] for i in range(n))
    count = paired = excess = 0
    for tail in permutations(range(1, n)):
        order = (0,) + tail
        tau = [0] * n
        for i, a in enumerate(order):
            tau[a] = order[(i + 1) % n]
        rho = [(a - 1) % n for a in tau]
        cycles = list(cycle_list(rho))
        check((n - len(cycles)) % 2 == 0)
        bound2 = 0
        for c in cycles:
            e = q = r = t = u = 0
            for i in c:
                j = rho[i]
                a, b, d = succ[i], succ[j], tau[i]
                check(b == d)
                e += det[i][b] - det[i][a]
                q += det[i][j]
                r += det[a][b]
                first = det[i][j] + det[j][b] - det[i][b]
                second = det[i][a] + det[a][b] - det[i][b]
                check(min(first, second) >= 0)
                t += first
                u += second
            check(e == q - t == r - u)
            if len(c) <= 2:
                check(q == r == 0 and e <= 0)
            bound2 += min(q, r)
        difference = sum(det[i][tau[i]] for i in range(n)) - area2
        check(difference <= bound2)
        if all(len(c) <= 2 for c in cycles):
            check(difference <= 0)
            paired += 1
        excess += difference > 0
        count += 1
    return count, paired, excess


if __name__ == "__main__":
    scalars()
    print("Scalar bounds verified")
    cases = [verify_size(n) for n in range(3, 10)]
    print("Orders, involutions, orders exceeding hull area:",
          tuple(map(sum, zip(*cases))))
