"""Finite checks for Pairing bit changes in square fillings of a circle.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter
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


def height(x, p):
    return (p - (x & ((1 << p) - 1)).bit_count()) + (x >> (p + 1)).bit_count()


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


def certify(data):
    W, ones = data["two"], data["ones"]
    B = boundary(8)
    V = sorted({x for q in W for x in q})
    E = {key(x, y) for q in W for x, y in pairs(q)}
    check(len(W) == 54 and len(V) == 55 and len(E) == 108, "base complex")
    check(all(len(q) == len(set(q)) == 4 for q in W), "four vertices")
    check(len({frozenset(key(x, y) for x, y in pairs(q)) for q in W}) == 54, "unique")
    for x, y in E:
        check(all(abs(a - b) == 1 for a, b in zip(vector(8, x), vector(8, y))), "edge")
    check(sides(W) == sides([B, B]), "oriented rim")
    I = intervals(W)
    check(all(len(t) == 64 for t in I), "forms")
    check(
        all(separated(a, b) or separated(b, a) for a, b in combinations(I, 2)),
        "hull pairs",
    )
    print(
        "Base squares, vertices, edges, hull pairs",
        len(W),
        len(V),
        len(E),
        len(W) * (len(W) - 1) // 2,
    )

    def label(u, j):
        return int(u in ones[j])

    check(len(ones) == 8 and sum(map(len, ones)) == 30, "support")
    check(all(not bit(u, j) for j, L in enumerate(ones) for u in L), "contexts")
    active, trans = [], [[] for _ in range(8)]
    domains = [[] for _ in range(8)]
    edges, squares, vertices = set(), set(), set()
    for q in W:
        varying = [j for j in range(8) if len({bit(x, j) for x in q}) == 2]
        mask = sum(1 << j for j in varying)
        x = q[0] & ~mask
        box = {x | k for k in range(256) if k & ~mask == 0}
        vertices.update(box)
        detected = []
        for j in varying:
            D = {z for z in box if not bit(z, j)}
            edges.update((z, j) for z in D)
            domains[j].append(D)
            if len({label(z, j) for z in D}) == 2:
                detected.append(j)
                trans[j].append(sorted(D))
        if detected:
            check(len(varying) == 2 and detected == varying, "two active directions")
            j, k = varying
            check(j % 2 == k % 2 and set(q) == box, "ordinary active box")
            check(
                all((a ^ b).bit_count() == 1 for a, b in pairs(q)),
                "ordinary active sides",
            )
            active.append([x, j, k])
        for j, k in combinations(varying, 2):
            for z in box:
                if bit(z, j) or bit(z, k):
                    continue
                squares.add((z, j, k))
                for t in (0, 1):
                    s = 0
                    if j % 2 == t:
                        s += label(z, j) + label(z ^ (1 << k), j)
                    if k % 2 == t:
                        s += label(z, k) + label(z ^ (1 << j), k)
                    check(s % 2 == 0, "cube parity")
    check(
        (len(vertices), len(edges), len(squares)) == (165, 493, 572), "union of boxes"
    )
    print(
        "Ordinary vertices, edges, squares of the boxes",
        len(vertices),
        len(edges),
        len(squares),
    )
    check(
        all((x, j) in edges for j, L in enumerate(ones) for x in L), "labels in boxes"
    )
    check(sorted(active) == data["active"], "active triples")
    check(list(map(sorted, trans)) == data["pairs"], "context table")
    comparisons = 0
    for j in range(8):
        A, B1 = trans[j]
        check(set(A).isdisjoint(B1) and len(A) == len(B1) == 2, "disjoint pairs")
        singletons = [{(1 << j) - 1}, {256 - (2 << j)}]
        domain = domains[j] + singletons
        for s, t in product(domain, repeat=2):
            comparisons += 1
            if not s & t:
                check(
                    any(
                        all(bit(a, h) != bit(b, h) for a, b in product(s, t))
                        for h in range(8)
                        if h != j
                    ),
                    "opposite fixed bits",
                )
            else:
                differences = [
                    (a, b) for a, b in product(s, t) if label(a, j) != label(b, j)
                ]
                if differences:
                    check(
                        any(
                            all(bit(a, h) != bit(b, h) for a, b in differences)
                            for h in range(8)
                            if h != j
                        ),
                        "one comparison bit",
                    )
    rim = [[], []]
    for x, y in pairs(B):
        j = (x ^ y).bit_length() - 1
        if label(min(x, y), j):
            rim[j % 2].append(j)
    check([sorted(L) for L in rim] == [[2, 4, 6], [1, 3, 7]], "rim tests")
    print(
        "Active squares, ordered comparisons, two rim counts",
        len(active),
        comparisons,
        *map(len, rim)
    )
    return V


def old_graph(data, V):
    W = data["two"]
    O = set(map(tuple, data["odd"]))
    H = [vector(8, x) for x in range(256)]
    N = [
        {y for y in range(256) if all(abs(a - b) == 1 for a, b in zip(h, H[y]))}
        for h in H
    ]
    K = {key(x, y) for q in W for x, y in pairs(q)}
    E = {(a, b) for a, b in combinations(V, 2) if b in N[a]}
    check(K <= E and O <= E and len(E) == 122 and len(O) == 26, "induced graph")

    def odd(q):
        return sum(key(x, y) in O for x, y in pairs(q)) % 2

    check(odd(boundary(8)), "old parity on the boundary")
    count = 0
    for a, b in combinations(V, 2):
        for x, y in combinations(sorted(N[a] & N[b] & set(V)), 2):
            if a < x:
                check(not odd([a, x, b, y]), "induced four-cycle")
                count += 1
    check(count == 117, "induced square count")
    adj = {x: {y for y in V if key(x, y) in K} for x in V}

    def closure(seed, links):
        reached = set(seed)
        while True:
            new = reached | {y for x in reached for y in links[x]}
            if new == reached:
                return reached
            reached = new

    check(closure([0], adj) == set(V), "connected side graph")
    parallel = {(x, y): set() for x, y in (K | {(y, x) for x, y in K})}
    diag = set()
    basis = {}
    for q in W:
        edges = {key(x, y) for x, y in pairs(q)}
        while edges and min(edges) in basis:
            edges ^= basis[min(edges)]
        if edges:
            basis[min(edges)] = edges
        for j in range(4):
            a, b, c, d = q[j:] + q[:j]
            diag.add((a, c))
            parallel[a, b].add((d, c))
            parallel[b, a].add((c, d))
    check(len(basis) == 53, "cycle rank")
    directed = closure([(0, 1)], parallel)
    check(
        len(directed) == 108 and set(key(*e) for e in directed) == K,
        "common directions",
    )

    I = intervals(W)
    tests = intervals([[x] for x in range(256)])

    def contact(q, A, B):
        return {
            x
            for x in q
            if all(
                (a != f or tests[x][j][0] == a) and (b != e or tests[x][j][0] == b)
                for j, ((a, b, _, _), (e, f, _, _)) in enumerate(zip(A, B))
            )
        }

    counts = Counter()
    for (q, A), (u, B) in combinations(zip(W, I), 2):
        common = set(q) & set(u)
        counts[len(common)] += 1
        if not common:
            check(
                any(a > f or e > b for (a, b, _, _), (e, f, _, _) in zip(A, B)),
                "strict gap",
            )
        else:
            T = contact(q, A, B)
            S = contact(u, B, A)
            check(
                common <= T & S and min(len(T), len(S)) == len(common), "contact hull"
            )
            if len(common) == 2:
                check(
                    all(any({x, y} == common for x, y in pairs(v)) for v in (q, u)),
                    "common edge",
                )
    check(counts == {0: 1217, 1: 106, 2: 108}, "contact types")
    print(
        "Induced edges, squares, boundary rank, directions",
        len(E),
        count,
        len(basis),
        len(directed),
    )
    print("Hull contacts", sorted(counts.items()))

    def visit(walk, length):
        x = walk[-1]
        if len(walk) == length:
            if walk[0] in adj[x] and walk[1] < x:
                yield walk
            return
        for y in sorted(adj[x]):
            if y > walk[0] and y not in walk:
                yield from visit(walk + [y], length)

    for length, tot, odd_count in [(4, 54, 0), (6, 116, 0), (8, 443, 29)]:
        Q = [q for x in V for q in visit([x], length)]
        cycles = [q for q in Q if odd(q)]
        check((len(Q), len(cycles)) == (tot, odd_count), "cycle enumeration")
        print("Length, cycles, odd cycles", length, len(Q), len(cycles))
    for q in cycles:
        for i in range(2):
            check(
                not all((q[a], q[(a + 2) % 8]) in diag for a in range(i, 8, 2)),
                "four diagonals",
            )
    return cycles, N


def obstruction(data, V, cycles, N):
    W = data["two"]
    v = data["boundary"]
    D = [W[i] for i in data["indices"]]
    check(
        len(D) == 26 and sides(D + [v]) == sides([boundary(8)]), "first part boundary"
    )
    cone = [[v[j], v[j + 1], v[(j + 2) % 8], 108] for j in (0, 2, 4, 6)]
    check(108 not in V and all(108 in N[x] for x in v[::2]), "cone")
    check(
        sides(cone) == sides([v]) and sides(cone + D) == sides([boundary(8)]), "split"
    )
    other = [q for q in W if q not in D] + [q[::-1] for q in cone]
    check(len(other) == 32 and sides(other) == sides([boundary(8)]), "second part")

    def radial(P):
        return sum(
            min(sum(bit(x, j) == b for x in P) for b in (0, 1)) for j in range(8)
        )

    def perimeter(q):
        return sum((x ^ y).bit_count() for x, y in pairs(q))

    check((perimeter(v), radial(v[::2])) == (12, 8), "attained cut cost")
    table = Counter()

    def record(P, b):
        centers = set.intersection(*(N[x] for x in P)) - set(V)
        if centers:
            table[len(P), b + 2 * radial(P)] += len(centers)

    for q in cycles:
        U = perimeter(q)
        for j in range(2):
            record(q[j::2], U)
        for j in range(8):
            q1 = q[j:] + q[:j]
            if q1[0] in N[q1[3]]:
                hexagon = q1[:1] + q1[3:]
                for k in range(2):
                    record(hexagon[k::2], U + 2 * (q1[0] ^ q1[3]).bit_count())
    check(table == {(4, 28): 4, (3, 28): 6, (3, 30): 72}, "minimum cut obstruction")
    print("Spokes and cut sum, counts", sorted(table.items()))
    print("Integral masses", len(D) + len(cone), len(other))


def path_checks():
    # Within a single selected interval the clipped lengths sum directly.
    # Gaps can only occur at integer endpoints. Include abutting intervals.
    count = 0
    for intervals_ in (
        [(0, 7)],
        [(0, 7), (7, 14)],
        [(0, 7), (8, 15)],
        [(0, 7), (10, 25)],
    ):
        for x in range(-4, 55):
            for y in range(x - 2, x + 3):

                def eta(h):
                    return int(any(2 * a <= h <= 2 * b for a, b in intervals_))

                total = sum(
                    abs(min(2 * b, max(2 * a, x)) - min(2 * b, max(2 * a, y)))
                    for a, b in intervals_
                )
                check(total <= eta(x) + eta(y), "half-integral variation")
                count += 1
    print("Midpoint comparisons", count)
    from math import factorial

    upper = sum(Fraction(1, factorial(i)) for i in range(7)) + Fraction(
        8, 7 * factorial(7)
    )
    A, alpha = Fraction(87, 16), Fraction(5, 3)
    check(2 * upper < A and A / 2 < alpha**2, "exponential and band bounds")
    check(
        3 + 4 * A < 14 * alpha + 2 * A and alpha * 7 + 3 * A < 14 * alpha + 2 * A,
        "other costs",
    )
    check(Fraction(1, 64) / Fraction(9, 32768) == Fraction(512, 9), "comparison")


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
    limit = A * A + max(14 * alpha + 2 * A, 7 * alpha + 3 * A)
    check(limit == Fraction(48979, 768) and limit < 64, "all scales")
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
    print("Upper bound for the weighted extension constant", limit, "< 64")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    V = certify(data)
    path_checks()
    cycles, N = old_graph(data, V)
    obstruction(data, V, cycles, N)
    tests = [test_sorting(5, moves, V) for moves in all_sortings(list(range(5)))]
    check(len(tests) == 768, "number of five-position sortings")
    print("Five positions, sortings and pair tests", len(tests), sum(tests))
    print("Two overlapping marks, pair tests", test_sorting(15, overlap(), V))
    cycle_test()
    prefix_test()
    grid_tests(data["two"])
    print("All finite certificates passed.")
