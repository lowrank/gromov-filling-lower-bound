"""Finite checks for first and last occurrences in square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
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


def odd_minimum(V, F, odd, free=()):
    G = lists(V, F)
    answer = 10000
    for root in V:
        queue = deque([(0, root, 0)])
        seen = set()
        while queue:
            l, x, b = queue.popleft()
            if (x, b) in seen:
                continue
            seen.add((x, b))
            if x == root and b:
                answer = min(answer, l)
                break
            for y in G[x]:
                e = key(x, y)
                step = int(e not in free)
                item = (l + step, y, b ^ int(e in odd))
                if step:
                    queue.append(item)
                else:
                    queue.appendleft(item)
    return answer


def path_tests(B, H, neighbors, V, R, K, E, O):
    minima = tuple(odd_minimum(V, F, O) for F in (K, E))
    check(minima == (8, 6), "odd girths")
    print("Odd girths", *minima)
    check(
        all(y in neighbors[x] for x, y in pairs([28, 60, 124, 238, 206, 154]))
        and sum(key(x, y) in O for x, y in pairs([28, 60, 124, 238, 206, 154])) % 2
        == 1,
        "example",
    )

    # Returning to the rim ends the path. Keep exactly one of the two directions.
    def paths(F, bound):
        G = lists(V, F - R)

        def walk(path, parity):
            x = path[-1]
            if len(path) > 1 and x in B:
                i = B.index(path[0])
                gap = (B.index(x) - i) % 16
                if 0 < gap < 8:
                    arc = [B[(i + j) % 16] for j in range(gap + 1)]
                    value = sum(key(a, b) in O for a, b in zip(arc, arc[1:])) % 2
                    yield path, gap, parity ^ value
                return
            if len(path) <= bound:
                for y in G[x]:
                    if y not in path:
                        yield from walk(path + [y], parity ^ int(key(x, y) in O))

        for root in B:
            yield from walk([root], 0)

    C = Counter()
    for path, gap, s in paths(E, 5):
        check(not s, "induced path")
        C[len(path) - 1] += 1
    print("Induced paths through length five", sorted(C.items()))
    counts = Counter()

    def common(seq):
        return set.intersection(*(neighbors[x] for x in seq))

    for path, gap, s in paths(K, 7):
        if not s:
            continue
        n = len(path) - 1
        counts[n, gap] += 1
        check(n in (6, 7), "base path length")
        for P in (path, path[::-1]):
            if n == 6:
                check(min((P[3] ^ x).bit_count() for x in B) >= 2, "middle separation")
                check(not common(P[2::2]), "three corners")
            if n == 7:
                check(not common(P[1::2]), "four corners")
    check(
        counts
        == Counter(
            {
                (6, 2): 1,
                (6, 4): 4,
                (6, 6): 3,
                (7, 1): 6,
                (7, 3): 28,
                (7, 5): 36,
                (7, 7): 20,
            }
        ),
        "exceptional path counts",
    )
    print("Base paths with opposite parity", sorted(counts.items()))


def cores(B, H, neighbors, V, R, K, E, O):
    values = Counter()
    for a in range(6):
        for b in range(a + 3, min(9, a + 6)):
            m = b - a
            P = [((h[a] - h[b] + m) // 2, (h[a] + h[b] - m) // 2) for h in H]
            for i in range(1, m - 1):
                for j in range(1, 7 - m):
                    ray = {
                        (x, y)
                        for x, y in E
                        if P[x][0] == P[y][0] > i and min(P[x][1], P[y][1]) == j
                    }
                    values[odd_minimum(V, E, O ^ ray, R)] += 1
    print("Tile test, minimum and frequency", sorted(values.items()))
    check(values == Counter({4: 50}), "center tiles")


def dense(g, m):
    """Build the sorting by grouping intersections of rational lines."""
    r = 1
    s = 8 * r
    n = s * m
    a, b = 0, n // 2
    lines = [(j, c) for j in reversed(range(s)) for c in range(m)]
    events = defaultdict(set)
    for p, q in combinations(range(n), 2):
        j, c = lines[p]
        h, d = lines[q]
        if j != h:
            x = Fraction(d - c, j - h)
            events[x, j * x + c].update([p, q])
    order = list(range(n))
    marks = 0
    simple = 0
    areas = set()

    def swap(i):
        nonlocal simple
        check(order[i] < order[i + 1], "not increasing")
        order[i], order[i + 1] = order[i + 1], order[i]
        simple += 1

    def reverse(i, length):
        for w in reversed(range(1, length)):
            for t in range(i, i + w):
                swap(t)

    for e in sorted(events):
        G = sorted(events[e])
        i = order.index(G[0])
        check(order[i : i + len(G)] == G, "event order")
        if len(G) < s:
            reverse(i, len(G))
            continue
        check(
            len(G) == s
            and sum(t < a for t in G) == 0
            and sum(t < b for t in G) == 4 * r,
            "two cuts",
        )
        U = sum(a <= t < b for t in order[:i])
        V = sum(t >= b for t in order[:i]) + sum(t < a for t in order[i + s :])
        patch = set(product(range(U, U + 4 * r), range(V, V + 4 * r)))
        check(areas.isdisjoint(patch), "overlap")
        areas.update(patch)
        cores = {(x, y) for x, y in patch if U < x < U + 3 and V < y < V + 3}
        check(len(cores) == 4, "core count")
        for j in range(g):
            for x, y in cores:
                h = j * n + x + y + 1
                check(
                    j * n < h < (j + 1) * n and (h // n) * n + n // 2 == j * n + b,
                    "second cut",
                )
        marks += 1
        order[i : i + s] = G[::-1]
    for i in range(0, n, m):
        reverse(i, m)
    check(order == list(reversed(range(n))), "terminal order")
    T = n * (n - 1) // 2
    check(simple + marks * s * (s - 1) // 2 == T, "sorting area")
    check(marks == sum(max(0, m - (s - 1) * abs(d)) for d in range(-m, m + 1)), "marks")
    check((g * n, g * marks, g * marks * 2) == (5600, 7000, 14000), "dense example")
    print("Positions, marks, pairs forced", g * n, g * marks, g * marks * 2)


if __name__ == "__main__":
    d = json.loads(Path(__file__).with_name("certificate.json").read_text())
    S = system(d)
    path_tests(*S)
    cores(*S)
    dense(10, 70)
    print("All finite certificates passed.")
