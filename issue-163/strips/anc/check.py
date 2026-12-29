"""Finite checks for strip projections in square fillings.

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


def constants():
    f = Fraction
    H = f(9, 2)

    def lipschitz(j):
        tau = (1 + 1 / H) * j
        check(tau <= H, "quadratic endpoint")
        return 19 * (1 + (H - 1 + tau) ** 2 / (4 * H))

    maximum = f(1, 4) * f(4, 19) ** 19
    check(f(19, 18) * H == f(19, 4), "maximizer")
    scale = 10**12
    for n, j, L in [(3 * scale, f(11, 100), 33), (5 * scale, f(18, 100), 34)]:
        check(n * maximum < j and lipschitz(j) < L, "size bound")
        check(3 + 6 * (H + j) < 33, "edges with one prescribed endpoint")
        print("Centers", n, "tail below", j, "slope at cutoff", lipschitz(j), "<", L)
    doubling = f(3, 2) ** 19 * (2**28 * maximum + f(2**35, 7**18) / (1 - f(1, 2**11)))
    crowd = 3 * scale * (maximum + f(16, 8**18) / (1 - f(1, 2**14)))
    check(doubling < f(7, 100) and crowd < f(11, 100), "geometric series")
    check(128**4 == 2**28 and 128**5 == 2**35, "doubling")
    check(
        12 * scale // 4 == 3 * scale and 2 * 10**13 // 4 == 5 * scale, "center counts"
    )
    check((34 - 27) * 12 * scale > 4 * 10**13, "boundary surplus")
    print("Doubling and concentration tails below 7/100 and 11/100.")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    finite(*system(data))
    constants()
    print("All finite certificates passed.")
