"""Exact checks for Pairwise independent thresholds in square fillings.
Python 3.10 or newer. Run from the extracted archive with python3 -B anc/check.py.
"""

from math import floor, ceil
from functools import lru_cache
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


def height(x, p):
    return (p - (x & ((1 << p) - 1)).bit_count()) + (x >> (p + 1)).bit_count()


def bit(x, p):
    return (x >> p) & 1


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
    W = data["two"]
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
    return V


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


def hull_contacts(W):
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
    print("Hull contacts", sorted(counts.items()))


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


def sq(x, j, k):
    a = 1 << j
    b = 1 << k
    return [x, x + a, x + a + b, x + b]


def digits(z):
    while z:
        u = z & -z
        yield u.bit_length() - 1
        z -= u


def changes(q, p):
    return [key(x, y) for x, y in pairs(q) if bit(x ^ y, p)]


def axes(q):
    return [p for p in range(8) if changes(q, p)]


def costs_for_bit(p, tiles, ordinary):
    """Exact minimum pairing costs indexed by prefixes of tile choices."""
    E = sorted({e for q in tiles + [boundary(8)] for e in changes(q, p)})
    H = [tuple(x + y for x, y in zip(vector(8, u), vector(8, v))) for u, v in E]
    dist = [
        [
            (
                (x[0] ^ y[0]).bit_count()
                if ordinary
                else max(abs(a - b) for a, b in zip(H[i], H[j])) // 2
            )
            for j, y in enumerate(E)
        ]
        for i, x in enumerate(E)
    ]

    def mask(q):
        return sum(1 << E.index(t) for t in changes(q, p))

    @lru_cache(None)
    def match(u):
        if not u:
            return 0
        i = (u & -u).bit_length() - 1
        w = u ^ (1 << i)
        return min(dist[i][j] + match(w ^ (1 << j)) for j in digits(w))

    m = [mask(boundary(8))]
    for q in tiles:
        h = mask(q)
        if h:
            m = [v for u in m for v in (u, u ^ h)]
    n = len(m)
    aux = [0] * n + list(map(match, m))
    for i in reversed(range(1, n)):
        aux[i] = min(aux[2 * i], aux[2 * i + 1])
    match.cache_clear()
    return aux


def costs_search(tiles, ordinary, limit):
    incident = [axes(q) for q in tiles]
    tables = [costs_for_bit(j, tiles, ordinary) for j in range(8)]
    indices = [1] * 8
    counts = Counter()
    found = []

    def visit(i, v):
        indices_total = sum(tables[p][indices[p]] for p in range(8))
        if indices_total > limit:
            return
        counts[i] += 1
        if i == len(tiles):
            found.append((v, indices_total))
            return
        for p in incident[i]:
            indices[p] *= 2
        visit(i + 1, v)
        if i or ordinary:
            for p in incident[i]:
                indices[p] += 1
            visit(i + 1, v + (1 << i))
        for p in incident[i]:
            indices[p] //= 2

    visit(0, 0)
    print("Directions per list", [sum(j in a for a in incident) for j in range(8)])
    print(
        "Retained prefixes",
        sum(counts.values()),
        [counts[i] for i in range(0, len(tiles) + 1, 5)],
        len(found),
    )
    return found


def matching_checks(data):
    main = data["two"]
    good = [i for i, q in enumerate(main) if len(axes(q)) == 2]
    check(len(good) == 45, "ordinary squares")
    extra = [sq(*x) for x in data["extra"]]
    tiles = [main[i] for i in good] + extra
    check(len({frozenset(q) for q in tiles}) == 50, "ordinary list")
    result = costs_search(tiles, True, 11)
    print("Ordinary low-cost choices", sorted(result))
    check(
        sorted(result) == [(42872365233997, 10), (879576083482445, 10)],
        "two alternatives",
    )
    check(good[19] == 23, "distinguishing tile")
    for code, value in result:
        print(
            "Old squares and extra mask",
            [i for k, i in enumerate(good) if bit(code, k)],
            code >> 45,
        )
        check((bit(code, 19), code >> 45) in [(1, 1), (0, 24)], "witness alternatives")
    seq = sorted(range(54), key=lambda i: -len(axes(main[i])))
    check(seq[:9] == [21, 45, 13, 17, 33, 34, 44, 22, 49], "order")
    result = costs_search([main[i] for i in seq], False, 12)
    parsed = sorted(
        (tuple(sorted(seq[k] for k in digits(v))), price) for v, price in result
    )
    expected = sorted(
        (tuple(sorted(data["patch"] + list(e))), 12)
        for e in [(), (20,), (48,), (20, 48)]
    )
    print("Height cost exceptions", parsed)
    check(parsed == expected, "unit price")
    rim = [12, 28, 60, 124, 252, 236, 204, 140]
    check(
        sides([main[i] for i in data["patch"]] + [rim]) == sides([boundary(8)]),
        "residual four positions",
    )
    check(
        all(
            max(abs(x - y) for x, y in zip(vector(8, a), vector(8, b)))
            == min(abs(i - j), 8 - abs(i - j))
            for i, a in enumerate(rim)
            for j, b in enumerate(rim)
        ),
        "isometric",
    )
    for i, p in [(20, 2), (48, 1)]:
        check(i not in data["patch"], "patch exceptions")
        check(len(changes(main[i], p)) == 2 and not changes(rim, p), "extra pair")


def check_mesh(X, r, data):
    plain = set(tuple(sorted(q)) for q in X if len(axes(q)) == 2)
    for step in sorted(
        set(range(54)) - {i for i, q in enumerate(X) if len(axes(q)) == 2}
    ):
        w = X[step]
        if not w[0].bit_count() % 2:
            w = w[1:] + w[:1]
        if r == 1:
            print(
                "Exceptional square",
                step,
                [
                    [j for j in digits(w[i] ^ w[k])]
                    for i, k in [(0, 1), (1, 2), (0, 3), (3, 2)]
                ],
            )
    cells = subdivision(X, r)
    side = defaultdict(list)
    count = Counter()
    exc = [13, 17, 22, 44, 49]
    for i, (q, m) in enumerate(cells):
        long = [key(x, y) for x, y in pairs(q) if (x ^ y).bit_count() > 1]
        for e in long:
            side[e].append(i)
        if long:
            count["nonordinary"] += 1
            continue
        active = sorted(set(j for x, y in pairs(q) for j in digits(x ^ y)))
        check(len(active) == 2, "cube square")
        (j, a), (k, b) = [divmod(t, r) for t in active]
        if j == k:
            check(m == 2, "correction array")
            continue
        y = 0
        for h in range(8):
            if h in (j, k):
                continue
            bits = {bit(w, h * r + d) for w in q for d in range(r)}
            check(len(bits) == 1, "constant groups")
            y |= bits.pop() << h
        old = i // (r * r)
        if old in exc:
            t = exc.index(old)
            check([y, j, k] == data["extra"][t], "additional tile")
            check(
                [a + b < r - 1, a + b > r - 1, a + b > r - 1, a < b, a < b][t],
                "triangle domains",
            )
            count[old] += 1
        else:
            check(tuple(sorted(sq(y, j, k))) in plain, "ordinary projection")
    check(all(count[i] == r * (r - 1) // 2 for i in exc), "triangle sizes")
    graph = defaultdict(set)
    for u, v in side.values():
        graph[u].add(v)
        graph[v].add(u)
    found = {next(iter(graph))}
    while True:
        new = found | {x for y in found for x in graph[y]}
        if new == found:
            break
        found = new
    check(
        len(found) == count["nonordinary"] == 4 * r * r + 5 * r * (r + 1) // 2,
        "one component",
    )
    # A matching ordinary chain, including one copy of each correction.
    order = [4, 5, 6, 7]
    old = [X[i] for i in data["patch"]]
    for p in [2, 1, 0, 2, 1, 2]:
        u = 12 + sum(1 << j for j in order[:p])
        old.append(sq(u, order[p], order[p + 1]))
        order[p], order[p + 1] = order[p + 1], order[p]
    check(
        order == [7, 6, 5, 4] and sides(old) == sides([boundary(8)]), "six interchanges"
    )

    def expanded(x):
        return sum(((1 << r) - 1) << (r * t) for t in digits(x))

    def crossing(q):
        a, b, d, e = q
        j = (a ^ b).bit_length() - 1
        k = (a ^ e).bit_length() - 1
        for u, v in product(range(r), repeat=2):

            def group(l, z):
                m = r - z if bit(a, l) else z
                return ((1 << m) - 1) << (r * l)

            def corner(s, t):
                return expanded(a & ~((1 << j) | (1 << k))) + group(j, s) + group(k, t)

            yield [
                corner(u, v),
                corner(u + 1, v),
                corner(u + 1, v + 1),
                corner(u, v + 1),
            ]

    chain = [f for q in old for f in crossing(q)] + [
        list(f) for f, m in cells if m == 2
    ]
    V = {frozenset(q) for q, _ in cells}
    count = sum(frozenset(q) not in V for q in chain)
    check(
        len(chain) == 8 * r * (8 * r - 1) // 2
        and sides(chain) == sides([boundary(8 * r)]),
        "integral equality case",
    )
    check(count == 6 * r * r - r * (r - 1) // 2, "equality count")
    prescribed = {tuple(canonical(list(f))): m for f, m in cells}
    oriented = Counter(tuple(canonical(f)) for f in chain)
    check(
        len(oriented) == len(chain)
        and sum(k not in prescribed for k in oriented) == count,
        "signed agreement on every inside occurrence",
    )
    print("Scale and ordinary outside count", r, count)


F = Fraction
S = [
    sq(x, j, k)
    for j, k in combinations(range(8), 2)
    for x in range(256)
    if not bit(x, j) and not bit(x, k)
]
E = {
    key(x, y): i
    for i, (x, y) in enumerate(
        (x, x + 2**p) for x in range(256) for p in range(8) if not bit(x, p)
    )
}


def sqedges(a):
    return sum(1 << E[key(x, y)] for x, y in pairs(a))


Q = [sqedges(s) for s in S]
M = sqedges(boundary(8))
nb = [[] for _ in E]

for q in Q:
    for i in digits(q):
        nb[i].append(q)


check(
    len(E) == 1024 and len(set(Q)) == 1792 and all(len(ns) == 7 for ns in nb),
    "ordinary cube",
)


def mincost(A, k=4):
    """Least price modulo the free tiles, truncated at k+1."""
    R = {}
    allE = M

    def red(v):
        while v:
            h = v.bit_length() - 1
            if h not in R:
                return (1 << h) | red(v ^ (1 << h))
            v ^= R[h]
        return v

    for a in A:
        b = sqedges(a)
        allE |= b
        z = red(b)
        if z:
            R[z.bit_length() - 1] = z
    b = red(M)
    if b == 0:
        return 0
    fee = {0: 0}

    # Extend while an uncancelled edge is outside the boundary graph.
    def walk(q, m):
        u = q & ~allE
        if not u:
            z = red(q)
            if z not in fee or fee[z] > m:
                fee[z] = m
            return
        if m == k or u.bit_count() > 4 * (k - m):
            return
        a = nb[u.bit_length() - 1]
        for f in a:
            walk(q ^ f, m + 1)

    for q in Q:
        if q & allE:
            walk(q, 1)
    # Combine cheapest representatives of the recorded residues.
    mns = {0: 0}
    for x, w in sorted(fee.items(), key=lambda z: z[1]):
        for y, v in list(mns.items()):
            if v + w <= k and mns.get(x ^ y, k + 1) > v + w:
                mns[x ^ y] = v + w
    return mns.get(b, k + 1)


def project(t):
    for i, q in enumerate(X):
        a, b, d, e = q
        if not a.bit_count() % 2:
            a, b, d, e = b, d, e, a
        for tri in [(a, b, d), (a, d, e)]:

            def point(j):
                z = [bit(x, j) for x in tri]
                if len(set(z)) == 1:
                    return None
                v = int(sum(z) == 1)
                return z.index(v), t[j] if v else 1 - t[j]

            J = {j: point(j) for j in range(8) if point(j) is not None}
            for j, k in combinations(J, 2):
                u, x = J[j]
                v, y = J[k]
                if u == v or x + y >= 1:
                    continue
                w = 3 - u - v
                P = [0] * 3
                P[u] = x
                P[v] = y
                P[w] = 1 - x - y
                z = sum(
                    1 << h
                    for h in range(8)
                    if h not in (j, k)
                    and sum(g * bit(s, h) for g, s in zip(P, tri)) > t[h]
                )
                yield (i, sq(z, j, k))


def forms():
    H = set()
    for i, q in enumerate(X):
        a, b, d, e = q
        if not a.bit_count() % 2:
            a, b, d, e = b, d, e, a
        for tri in [(a, b, d), (a, d, e)]:
            s = [[] for j in range(3)]
            for j in range(8):
                z = [bit(x, j) for x in tri]
                if len(set(z)) == 1:
                    continue
                v = int(sum(z) == 1)
                s[z.index(v)].append(j + 1 if v else -j - 1)
            for T in s:
                for m, n in combinations(T, 2):
                    H.add(tuple(sorted([m, -n])))
            for u, v in combinations(s, 2):
                for m, n in product(u, v):
                    H.add(tuple(sorted([m, n])))
            for l in product(*s):
                H.add(tuple(sorted(l)))
    return H


def polys(A):
    H = set()
    for C in forms() | {(j + 1,) for j in range(8)}:
        w = tuple(
            sum((1 if j > 0 else -1) * A[abs(j) - 1][k] for j in C) for k in range(2)
        )
        if w == (0, 0):
            return None
        H.add(w if w > (0, 0) else (-w[0], -w[1]))
    check(len(H) == 30, "threshold normals")
    cells = [[(F(x), F(y)) for x, y in [(0, 0), (1, 0), (1, 1), (0, 1)]]]
    for a, b in sorted(H):
        R = []
        for P in cells:
            vals = [a * x + b * y for x, y in P]
            mn, mx = min(vals), max(vals)
            cut = range(floor(mn) + 1, ceil(mx))
            if not cut:
                R.append(P)
                continue
            fragments = [[] for k in range(len(cut) + 1)]
            for ((x, y), (xx, yy)), (u, v) in zip(pairs(P), pairs(vals)):
                for j, l in enumerate(cut):
                    if u <= l:
                        fragments[j].append((x, y))
                        if u < l:
                            break
                else:
                    fragments[-1].append((x, y))
                indices = range(len(cut))
                for j in indices if u < v else reversed(indices):
                    l = cut[j]
                    if min(u, v) < l < max(u, v):
                        q = ((l - u) * xx + (v - l) * x) / (v - u), (
                            (l - u) * yy + (v - l) * y
                        ) / (v - u)
                        fragments[j].append(q)
                        fragments[j + 1].append(q)
            R.extend(fragments)
        check(sum(area(p) for p in R) == 1, "unit area after each subdivision")
        for p in R:
            check(
                area(p) > 0
                and all(
                    (u - x) * (t - y) >= (v - y) * (s - x)
                    for (x, y), (u, v) in pairs(p)
                    for s, t in p
                ),
                "oriented convex region",
            )
        cells = R
    for p in cells:
        for a, b in H:
            values = [a * x + b * y for x, y in p]
            check(ceil(max(values)) - floor(min(values)) == 1, "single threshold strip")
    return cells


def area(P):
    return sum(x * b - y * a for (x, y), (a, b) in pairs(P)) / 2


def tmid(P, A):
    x, y = [sum(z) / len(z) for z in zip(*P)]
    return [(a * x + b * y) % 1 for a, b in A]


def check_width_five():
    """Exhaustive cross-check of the elementary five-position argument."""
    H = [vector(5, x) for x in range(32)]
    nb = [
        {y for y in range(32) if max(abs(a - b) for a, b in zip(v, H[y])) == 1}
        for v in H
    ]

    def triangle(a, b, d):
        # Twice the sum of the projected areas.
        x, y = a ^ b, b ^ d
        p, q, r = (x & ~y).bit_count(), (y & ~x).bit_count(), (x & y).bit_count()
        return p * q + q * r + r * p

    counts = Counter()
    for a, d in combinations(range(32), 2):
        for b, e in combinations(sorted(nb[a] & nb[d]), 2):
            if a >= b or ((a ^ b) | (a ^ d) | (a ^ e)) != 31:
                continue
            weights = [(x ^ y).bit_count() for x, y in pairs([a, b, d, e])]
            value = min(
                sum(h * (5 - h) for h in weights),
                2 * (triangle(a, b, d) + triangle(d, e, a)),
                2 * (triangle(b, d, e) + triangle(e, a, b)),
            )
            check(value <= 22, "five-position area")
            counts[value] += 1
    check(max(counts) == 22, "tight five-position local price for these choices")
    print(
        "Five-position squares and four times area",
        sum(counts.values()),
        sorted(counts.items()),
    )


def integral(slopes):
    check(
        all(a * d != b * c for (a, b), (c, d) in combinations(slopes, 2)),
        "pairwise independence",
    )
    cells = polys(slopes)
    check(cells is not None, "no persistent threshold ties")
    parts = Counter()
    num = Counter()
    amounts = {}
    for P in cells:
        w = area(P)
        check(w > 0, "cell orientation")
        t = tmid(P, slopes)
        A = tuple(tuple(q) for i, q in project(t))
        if A not in amounts:
            amounts[A] = mincost(A)
        z = amounts[A]
        parts[z] += w
        num[z] += 1
    print("Chambers, ordered tile lists", len(cells), len(amounts))
    print("Chamber counts", sorted(num.items()))
    print("Chamber areas", sorted(parts.items()))
    check(
        sum(parts.values()) == 1 and len(cells) == 932 and len(amounts) == 681,
        "chambers",
    )
    check(
        [num[j] for j in range(1, 6)] == [13, 50, 121, 439, 309]
        and [parts[j] for j in range(1, 6)]
        == [
            F(137, 10080),
            F(432191, 8648640),
            F(2451733, 18258240),
            F(10803293, 23474880),
            F(56190509, 164324160),
        ],
        "distribution of truncated prices",
    )
    result = sum(v * w for v, w in parts.items())
    check(
        result == Fraction(8793397, 2162160) > Fraction(61, 15), "projected lower bound"
    )
    print("Mean lower bound", result)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    X = data["two"]
    V = certify(data)
    hull_contacts(X)
    cases, N = old_graph(data, V)
    obstruction(data, V, cases, N)
    matching_checks(data)
    for r in (1, 2, 3, 4, 7):
        check_mesh(X, r, data)
    check_width_five()
    integral(data["slopes"])
    print("All finite certificates passed.")
