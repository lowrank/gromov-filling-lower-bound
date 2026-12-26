"""Check the numerical estimates and test the cyclic counting up to nine sites.

The exhaustive tests are consistency checks. The paper proves the estimates
for arbitrary finite fans without an upper bound on their size.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations


def require(condition):
    if not condition:
        raise ValueError("verification failed")


def atan(x, m):
    return sum(Q((-1) ** j, (2 * j + 1) * x ** (2 * j + 1)) for j in range(m))


def area():
    pi = 16 * atan(5, 14) - 4 * atan(239, 13)  # strict lower bound
    sqrt3 = Q(173205081, 10**8)  # strict upper bound
    require(sqrt3**2 > 3)
    a = Q(622441, 100000)
    n = 374
    support = pi * (2 * pi - a) / 2
    prob = 8 * pi / (3 * sqrt3 * n**2) * (2 * pi * (1 - Q(7, 3 * n)) / a - 1)
    require(support > Q(9232, 100000))
    require(4 * support > Q(36929, 100000))
    require(prob > Q(10874, 10**11))
    print("Support, probability and jump thresholds verified")


def count(n):
    cases = 0
    triples = list(combinations(range(n), 3))
    for tail in permutations(range(1, n)):
        cycle = (0,) + tail
        succ = [0] * n
        pos = [0] * n
        for idx, a in enumerate(cycle):
            pos[a] = idx
            succ[a] = cycle[(idx + 1) % n]
        perm = succ[-1:] + succ[:-1]  # sigma after tau inverse
        visited = set()
        components = 0
        for a in range(n):
            if a in visited:
                continue
            components += 1
            while a not in visited:
                visited.add(a)
                a = perm[a]
        moved = sum(i != j for i, j in enumerate(perm))
        require((n - components) % 2 == 0 and moved <= 2 * (n - components))

        bad = [0] * n
        for i, j, k in triples:
            if (pos[k] - pos[i]) % n < (pos[j] - pos[i]) % n:
                bad[i] += 1
                bad[j] += 1
                bad[k] += 1
        pivot = bad.index(min(bad))
        linear = [(pos[(pivot + j) % n] - pos[pivot]) % n for j in range(1, n)]
        inverted = [(a, b) for a, b in combinations(linear, 2) if a > b]
        require(len(inverted) == bad[pivot])
        deleted = {a for a, b in inverted}
        kept = [a for a in linear if a not in deleted]
        require(kept == sorted(kept) and len(deleted) * n <= sum(bad))
        cases += 1
    return cases


if __name__ == "__main__":
    area()
    print(sum(count(n) for n in range(3, 10)), "cyclic orders checked")
