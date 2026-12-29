"""Finite checks for localizing strip area in square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter, defaultdict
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


def vector(n, x):
    return tuple((x ^ ((1 << i) - 1)).bit_count() for i in range(n))


def boundary(n):
    return [(1 << i) - 1 for i in range(n)] + [(1 << n) - (1 << i) for i in range(n)]


def canonical(q):
    i = q.index(min(q))
    return tuple(q[i:] + q[:i])


def triangles(X):
    T = []
    for q in X:
        if not q[0].bit_count() % 2:
            q = q[1:] + q[:1]
        a, b, c, d = q
        T.extend([(a, b, c), (a, c, d)])
    return T


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def intervals(F):
    # Twice each coordinate, and each sum and difference of two coordinates.
    def forms(p):
        return tuple(
            p[i] + s * p[j]
            for i in range(8)
            for j in range(i + 1)
            for s in (1, -1)
            if i != j or s == 1
        )

    H = [forms(vector(8, x)) for x in range(256)]
    return [
        [
            (min(t), max(t), t.count(min(t)), t.count(max(t)))
            for t in zip(*(H[x] for x in q))
        ]
        for q in F
    ]


def separated(p, q):
    return any(
        a > f or (a == f and min(c, h) <= 2) for (a, b, c, d), (e, f, g, h) in zip(p, q)
    )


def neighbors(T):
    V = intervals(T)
    C = [{i} for i in range(len(T))]
    for i, j in combinations(range(len(T)), 2):
        if all(max(a - f, e - b) < 3 for (a, b, c, d), (e, f, g, h) in zip(V[i], V[j])):
            C[i].add(j)
            C[j].add(i)
    return C


def variants(q):
    return {w[i:] + w[:i] for w in (q, q[::-1]) for i in range(len(q))}


def odd_lists(C, w, k):
    # i is the least label. For four labels, j is opposite i.
    Q = set()
    for i, j in combinations(range(len(C)), 2):
        common = [a for a in C[i] & C[j] if a > i and a != j]
        if k == 3:
            if j not in C[i]:
                continue
            for a in common:
                if a > j and w[i, j] ^ w[j, a] ^ w[a, i]:
                    Q.add((i, j, a))
        else:
            for a, b in combinations(common, 2):
                if w[i, a] ^ w[a, j] ^ w[j, b] ^ w[b, i]:
                    Q.add((i, a, j, b))
    # Opposite repetitions have even parity. An adjacent repetition
    # may occur because different points can be in the same triangle.
    if k == 4:
        for i, j, a in odd_lists(C, w, 3):
            Q.update([(i, i, j, a), (i, j, j, a), (i, j, a, a)])
    return Q


def eliminate(T, Q, tests, k):
    H = [[vector(8, x) for x in t] for t in T]
    for u in tests:
        check(
            len(u) == k
            and all(len(row) == 8 and all(type(t) is int for t in row) for row in u),
            "separator",
        )
        m = sum(abs(x) for v in u for x in v)
        check(m > 0, "zero separator")
        v = [tuple(a - b for a, b in zip(u[i], u[i - 1])) for i in range(k)]
        L = [[min(dot(p, r) for p in t) for t in H] for r in v]
        if k == 3:
            A, B, D = L

            def covered(q):
                return any(2 * (A[a] + B[b] + D[d]) >= 3 * m for a, b, d in variants(q))

        else:
            A, B, D, E = L

            def covered(q):
                return any(
                    2 * (A[a] + B[b] + D[d] + E[e]) >= 3 * m
                    for a, b, d, e in variants(q)
                )

        Q = {q for q in Q if not covered(q)}
    return Q


def moving(data):
    X = data["two"]
    P = intervals(X)
    check(
        all(separated(p, q) or separated(q, p) for p, q in combinations(P, 2)),
        "crossing parent faces",
    )
    T = triangles(X)
    C = neighbors(T)
    w = {(i, j): 0 for i, A in enumerate(C) for j in A}
    for i, j in data["links"]:
        check(i < j and j in C[i] and not w[i, j], "odd link")
        w[i, j] = w[j, i] = 1
    B = boundary(8)
    # Each selected label contains the entire coarse boundary edge.
    path = [next(i for i, t in enumerate(T) if a in t and b in t) for a, b in pairs(B)]
    check(sum(w[e] for e in pairs(path)) % 2 == 1, "boundary parity")
    print(
        "Triangle labels, links, odd links",
        len(T),
        (len(w) - len(T)) // 2,
        len(data["links"]),
    )
    for k, key in [(3, "triangles"), (4, "quadruples")]:
        Q = odd_lists(C, w, k)
        out = eliminate(T, Q, data[key], k)
        print(
            "Length, odd lists, tests, remaining", k, len(Q), len(data[key]), len(out)
        )
        check((len(Q), len(out)) == {3: (122, 0), 4: (9739, 231)}[k], "polygon tests")
    V = {u for q in out for u in variants(q)}
    Bins = defaultdict(list)
    for q in V:
        for i in range(4):
            Bins[i, q[:i] + q[i + 1 :]].append(q)
    sizes = []
    while V:
        start = V.pop()
        seen = {start}
        todo = [start]
        while todo:
            q = todo.pop()
            for i in range(4):
                for u in Bins[i, q[:i] + q[i + 1 :]]:
                    if u in V and u[i] in C[q[i]]:
                        V.remove(u)
                        seen.add(u)
                        todo.append(u)
        check(all(q[1:] + q[:1] not in seen for q in seen), "quarter-turn path")
        sizes.append(len(seen))
    check(sizes == [231] * 8, "components")
    print("Component sizes", sizes)


def subdivision(X, r):
    """Build all squares at a sample mesh and sum their sides directly."""
    n = 8 * r

    def word(F):
        vals = F + [n - F[0]]
        seq = [
            max(vals[j] - s, vals[j + 1] - (r - s)) for j in range(8) for s in range(r)
        ] + [vals[-1]]
        a = sum(1 << j for j in range(n) if seq[j] > seq[j + 1])
        check(vector(n, a) == tuple(seq[:-1]), "interpolated word")
        return a

    total = Counter()
    cells = []
    oriented = set()

    def square(q, copies=1):
        check(len(set(q)) == 4, "degenerate refined face")
        u = canonical(q)
        check(
            u not in oriented and canonical(q[::-1]) not in oriented, "coincident cells"
        )
        oriented.add(u)
        cells.append((tuple(q), copies))
        for a, b in pairs(q):
            check(
                all(abs(p - t) == 1 for p, t in zip(vector(n, a), vector(n, b))),
                "bad refined edge",
            )
            total[a, b] += copies
            total[b, a] -= copies

    for q in X:
        if not q[0].bit_count() % 2:
            q = q[1:] + q[:1]
        corners = [vector(8, t) for t in q]

        def grid(x, y):
            return word(
                [
                    (r - max(x, y)) * a
                    + max(x - y, 0) * b
                    + min(x, y) * c
                    + max(y - x, 0) * d
                    for a, b, c, d in zip(*corners)
                ]
            )

        A = {(x, y): grid(x, y) for x in range(r + 1) for y in range(r + 1)}
        for x, y in product(range(r), repeat=2):
            square([A[x, y], A[x + 1, y], A[x + 1, y + 1], A[x, y + 1]])
    for m in range(8):

        def interval(i, j):
            return ((1 << n) - (1 << ((m + 1) * r))) + sum(
                1 << (m * r + k) for k in range(i, j + 1)
            )

        for i, j in combinations(range(r), 2):
            square(
                [
                    interval(i + 1, j - 1),
                    interval(i, j - 1),
                    interval(i, j),
                    interval(i + 1, j),
                ],
                2,
            )
    for a, b in pairs(boundary(n)):
        total[a, b] -= 2
        total[b, a] += 2
    check(not any(total.values()), "subdivision boundary")
    check(
        len(oriented) + 8 * r * (r - 1) // 2 == 62 * r * r - 8 * r, "subdivision mass"
    )
    print("Mesh and verified two-turn mass", r, 62 * r * r - 8 * r)

    return cells


def cycle_test():
    checked = 0
    for n in range(3, 13):
        rim = boundary(n)
        for s in range(1 << n):
            distances = [(w ^ s).bit_count() for w in rim]
            for q in range(n // 3 + 1):
                endpoints = sum(min(a, b) <= q for a, b in pairs(distances))
                active = sum(
                    min(height(s, p), n - 1 - height(s, p)) <= q for p in range(n)
                )
                check(
                    active <= endpoints and active <= max(3 * q, 2 * q + 2),
                    "retained bits",
                )
                if n > 3 * q:
                    diff = 0
                    for w, d in zip(rim, distances):
                        if d <= q:
                            diff |= w ^ s
                    check(
                        diff.bit_count() <= 2 * q and endpoints <= 2 * q + 2,
                        "arc bound",
                    )
                checked += 1
    print("Rim tests for lengths 3 through 12", checked)


def prefix_test():
    cases = 0
    for m in range(1, 15):
        for left in range(m):
            for right in range(left + 1, m + 1):
                interval = (1 << right) - (1 << left)
                for b in range(m + 1):
                    prefix = (1 << b) - 1
                    a = [bit(interval, p) - bit(prefix, p) for p in range(m)]
                    partial = [0]
                    for t in a:
                        partial.append(partial[-1] + t)
                    j = max(partial) - min(partial)
                    charged = set(range(max(left, right - j), right))
                    charged.update(range(min(left, j)))
                    charged.update(range(right, min(right + j, m)))
                    check(
                        all(t == 0 or p in charged for p, t in enumerate(a)),
                        "interval coverage",
                    )
                    cases += 1
    print("Comparisons of intervals with prefixes", cases)


def grid_tests(X):
    count = Counter()
    for q in X:
        varying = 0
        for t in q:
            varying |= t ^ q[0]
        count[varying.bit_count()] += 1
    check(count == {2: 45, 3: 2, 4: 5, 6: 2}, "varying groups")
    print("Varying groups per square", sorted(count.items()))
    A = Fraction(87, 16)
    alpha = Fraction(5, 3)
    check(
        A * A + 3 < Fraction(163, 5) and alpha**2 > A / 2,
        "retained estimate and bandwidth",
    )
    limit = A * A + max(14 * alpha + 2 * A, 7 * alpha + 3 * A)
    check(limit == Fraction(48979, 768) and limit < 64, "all scales")
    check(Fraction(9, 8 * 64**2) == Fraction(9, 32768), "outside mass")
    check(2 * 334 >= 15 + 163 * 4 and Fraction(5, 2) * 56 == 140, "mixed estimate")
    for r in (1, 2, 3, 4, 6):
        cells = subdivision(X, r)
        mask = (1 << r) - 1
        for q, copies in cells:
            for x in q:
                groups = [(x >> (r * i)) & mask for i in range(8)]
                if copies == 1:
                    check(all(t & (t + 1) == 0 for t in groups), "prefix group")
                    check(sum(0 < t < mask for t in groups) <= 6, "six groups")
                else:
                    check(
                        any(
                            all(t == 0 for t in groups[:i])
                            and all(t == mask for t in groups[i + 1 :])
                            and groups[i]
                            in {
                                (1 << v) - (1 << u)
                                for u in range(r + 1)
                                for v in range(u, r + 1)
                            }
                            for i in range(8)
                        ),
                        "correction word",
                    )
    print("Upper bound for the full extension constant", limit, "< 64")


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
    moving(data)
    cycle_test()
    prefix_test()
    grid_tests(data["two"])
    print("All finite certificates passed.")
