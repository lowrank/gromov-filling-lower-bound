"""Finite checks for crossing ranks and the cost of splitting square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pairs(walk):
    return zip(walk, walk[1:] + walk[:1])


def key(x, y):
    return (min(x, y), max(x, y))


def sides(cycles):
    c = Counter()
    for q in cycles:
        for s, t in pairs(q):
            c[s, t] += 1
            c[t, s] -= 1
    return {e: v for e, v in c.items() if v}


def system(d):
    B = [(1 << i) - 1 for i in range(8)] + [256 - (1 << i) for i in range(8)]
    R = {key(x, y) for x, y in pairs(B)}
    H = [[(x ^ b).bit_count() for b in B] for x in range(256)]
    neighbors = [
        {y for y, g in enumerate(H) if all(abs(a - b) == 1 for a, b in zip(h, g))}
        for h in H
    ]
    W = d["two"]
    V = sorted({x for q in W for x in q})
    K = {key(x, y) for q in W for x, y in pairs(q)}
    E = {(x, y) for x, y in combinations(V, 2) if y in neighbors[x]}
    O = set(map(tuple, d["odd"]))
    check(
        len(W) == 54 and len(V) == 55 and len(K) == 108 and len(E) == 122, "graph sizes"
    )
    check(R <= K <= E and len(O) == 26 and O <= E, "edge sets")
    check(sides(W) == sides([B, B]) and len(O & R) % 2 == 1, "boundary")
    check(all(len(q) == 4 and len(set(q)) == 4 for q in W), "base faces")
    check(
        len({frozenset(key(x, y) for x, y in pairs(q)) for q in W}) == 54, "simple list"
    )
    mask = d["mask"]
    A = [q for q, f in zip(W, mask) if f == "1"]
    v = d["rim"] * 2
    D = [[108] + v[j : j + 3] for j in range(0, 8, 2)]
    check(
        len(mask) == 54
        and len(A) == 25
        and all(
            len(set(q)) == 4 and all(y in neighbors[x] for x, y in pairs(q)) for q in D
        ),
        "split",
    )
    check(sides(A + D) == sides([B]), "one turn")
    total = 0
    for x, z in combinations(V, 2):
        for y, t in combinations(sorted((neighbors[x] & neighbors[z]) & set(V)), 2):
            if y <= x:
                continue
            total += 1
            check(
                sum(key(a, b) in O for a, b in pairs([x, y, z, t])) % 2 == 0,
                "odd square",
            )
    check(total == 117, "square count")
    print(
        "Vertices, original and induced edges, induced squares",
        len(V),
        len(K),
        len(E),
        total,
    )
    print("Two turns and split", len(W), len(A) + len(D), len(W) - len(A) + len(D))
    return B, H, neighbors, V, R, K, E, O


def lists(V, F):
    G = {x: [] for x in V}
    for x, y in sorted(F):
        G[x].append(y)
        G[y].append(x)
    return G


def finite(B, H, N, V, R, K, E, O):
    check(Counter((x ^ y).bit_count() for x, y in E) == {1: 98, 3: 24}, "lengths")
    complementary = [(x, y) for x, y in combinations(V, 2) if x ^ y == 255]
    check(
        len(complementary) == 8
        and all(
            max(abs(u - v) for u, v in zip(H[x], H[y])) == 8 for x, y in complementary
        ),
        "complementary heights",
    )
    # Check the strip step rule at all edges on eight positions.
    for x in range(256):
        for y in N[x]:
            for i in range(8):
                h = height(x, i)
                k = height(y, i)
                check(2 * h + 1 == H[x][i] + H[x][i + 1], "strip formula")
                check(abs(h - k) + ((x ^ y) >> i & 1) == 1, "strip step")
    check(strip_area(B) == 56, "strip area")
    G = lists(V, E - R)
    counts = Counter()

    def visit(P):
        x = P[-1]
        if len(P) > 1 and x in B:
            gap = (B.index(x) - B.index(P[0])) % 16
            check(0 < gap < 16 and min(gap, 16 - gap) <= len(P) - 1, "gap")
            if gap < 8:
                cycle = P + [B[(B.index(x) - j) % 16] for j in range(1, gap)]
                check(
                    sum(key(i, j) in O for i, j in pairs(cycle)) % 2 == 0,
                    "short path parity",
                )
                counts[len(P) - 1] += 1
            return
        if len(P) < 6:
            for y in G[x]:
                if y not in P:
                    visit(P + [y])

    for x in B:
        visit([x])
    check(counts == {2: 5, 3: 52, 4: 92, 5: 308}, "counts")
    print("Paths by length", sorted(counts.items()))
    print("All short paths even after closure. Rim strip area", strip_area(B))


def height(x, p):
    return (p - (x & ((1 << p) - 1)).bit_count()) + (x >> (p + 1)).bit_count()


def strip_area(P):
    # A ray going to the right from a tile center meets the side at bit 1.
    tiles = set()
    for x, y in pairs(P):
        for p in range(8):
            if (x & y) >> p & 1:
                tiles.symmetric_difference_update(
                    {(p, min(height(x, p), height(y, p)))}
                )
    return len(tiles)


def harmonic(j):
    i = j
    remainder = Fraction(1)
    while remainder > Fraction(1, i):
        remainder -= Fraction(1, i)
        i += 1
    return i - 1 + remainder * i


def constants():
    from math import factorial

    f = Fraction
    A = f(87, 16)
    L = f(163, 5)
    upper = sum(f(1, factorial(i)) for i in range(7)) + f(8, 7 * factorial(7))
    check(2 * upper < A, "exponential bound")
    Z = [0] + [harmonic(j) for j in range(1, 9)]
    check(
        Z[1:]
        == [
            1,
            f(11, 3),
            f(127, 20),
            f(2279, 252),
            f(27169, 2310),
            f(347785, 24024),
            f(2339913, 136136),
            f(77218649, 3879876),
        ],
        "harmonic endpoints",
    )
    interior = [(2 * Z[j] + 7) / max(1, j / A) for j in range(5, 9)]
    tail = A**2 + 5 * A / 9
    incident = sum(
        (2 * Z[j] + 8) * (f(j + 1, j) - f(j, j + 1)) / 2 for j in range(1, 6)
    )
    print("Interior bounds", *interior, "tail", tail, "incident", incident)
    check(incident == f(16577, 525) and max(interior + [tail, incident]) < L, "cost")
    check(
        [f(5, 2) * x for x in [2 * L, 66, 6, (L - 3) / 2, (L - 27) / 2]]
        == [163, 165, 15, 37, 7],
        "charge",
    )


def bit(x, p):
    return (x >> p) & 1


def all_sortings(order):
    moves = [i for i in range(len(order) - 1) if order[i] < order[i + 1]]
    if not moves:
        yield []
    for i in moves:
        new = order.copy()
        new[i], new[i + 1] = new[i + 1], new[i]
        for tail in all_sortings(new):
            yield [(i, 2)] + tail


def overlap():
    steps = [(7, 8), (0, 8)]
    order = [14] + list(range(6, -1, -1)) + list(range(13, 6, -1))
    while True:
        i = next((i for i in range(14) if order[i] < order[i + 1]), None)
        if i is None:
            return steps
        order[i], order[i + 1] = order[i + 1], order[i]
        steps.append((i, 2))


def words(n, steps, V):
    order = list(range(n))
    exceptional = {}

    def prefixes():
        word = 0
        exceptional[0] = set()
        for p in order:
            word |= 1 << p
            check(not exceptional.get(word), "ordinary after private")
            exceptional[word] = set()

    prefixes()
    for i, size in steps:
        block = order[i : i + size]
        check(sorted(block) == block and len(block) == size, "sorting")
        order[i : i + size] = block[::-1]
        prefixes()
        if size == 8:
            fixed = sum(1 << p for p in order[:i])
            for v in V:
                x = fixed + sum(bit(v, j) << p for j, p in enumerate(block))
                if x not in exceptional:
                    exceptional[x] = set(block)
                else:
                    check(not exceptional[x], "private overlap")
    check(order == list(reversed(range(n))), "final order")
    return exceptional


def crossing_ranks(x, J, n, steps):
    # The order at steps involving a nonexceptional position is independent
    # of the chosen refinement of its own private mark.
    order = list(range(n))
    ranks = [[] for _ in range(n)]
    for i, size in steps:
        for end in range(i + size - 1, i, -1):
            for a in range(i, end):
                p, q = order[a : a + 2]
                check(p < q, "increasing interchange")
                if not bit(x, p) and bit(x, q):
                    m = 1 + sum(1 - bit(x, v) for v in order[:a])
                    m += sum(bit(x, v) for v in order[a + 2 :])
                    for v in (p, q):
                        if v not in J:
                            ranks[v].append(m)
                order[a], order[a + 1] = q, p
    for p in range(n):
        if p not in J and bit(x, p):
            first = 1 + height(x, p)
            ranks[p].extend(range(first, 2 * n + 1))
    tally = Counter(m for a in ranks for m in a)
    check(all(count <= 2 * m for m, count in tally.items()), "rank multiplicity")
    return ranks


def test_sorting(n, steps, V):
    J = words(n, steps, V)
    ranks = {x: crossing_ranks(x, J[x], n, steps) for x in J}
    count = 0
    for x, y in combinations(J, 2):
        d = (x ^ y).bit_count()
        for p in range(n):
            if bit(x ^ y, p) and p not in J[x] and p not in J[y]:
                a = sorted(ranks[x][p] + ranks[y][p])
                check(len(a) >= n + 1, "rank list")
                check(all(m <= d + t for t, m in enumerate(a)), "rank pairing")
                count += 1
    return count


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    graph = system(data)
    finite(*graph)
    constants()
    V = graph[3]
    tests = [test_sorting(5, moves, V) for moves in all_sortings(list(range(5)))]
    check(len(tests) == 768, "number of five-position sortings")
    print("Five positions, sortings and pair tests", len(tests), sum(tests))
    print("Two overlapping marks, pair tests", test_sorting(15, overlap(), V))
    print("All finite certificates passed.")
