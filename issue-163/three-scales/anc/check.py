"""Finite checks for Extending vertex labels in square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter, deque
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


def parity(edges, Q, B):
    index = {e: i for i, e in enumerate(sorted(edges))}
    basis = {}
    for q in Q + [B]:
        mask = sum(1 << index[key(x, y)] for x, y in pairs(q))
        val = int(q == B)
        while mask:
            p = mask.bit_length() - 1
            if p not in basis:
                basis[p] = mask, val
                break
            v, b = basis[p]
            mask ^= v
            val ^= b
        check(mask or val == 0, "parity equations")
    solution = 0
    for p, (mask, val) in sorted(basis.items()):
        if (solution & mask).bit_count() % 2 != val:
            solution += 1 << p
    w = {k: bit(solution, i) for k, i in index.items()}
    check(
        all(sum(w[key(x, y)] for x, y in pairs(q)) % 2 == 0 for q in Q)
        and sum(w[key(x, y)] for x, y in pairs(B)) % 2 == 1,
        "edge cochain",
    )
    return w, len(basis)


def local(W, r):
    n = 8*r
    cells = subdivision(W, r)
    rim = boundary(n)
    V = sorted({v for q, _ in cells for v in q})
    H = {x: vector(n, x) for x in V}
    near = {x: set() for x in V}
    for x, y in combinations(V, 2):
        d = max(abs(a-b) for a, b in zip(H[x], H[y]))
        check((x ^ y).bit_count() <= max(d, min(3*d, 21)), "Hamming bound")
        if d == 1:
            near[x].add(y)
            near[y].add(x)
    E = {key(x, y) for x in V for y in near[x]}
    Q = [
        [x, y, z, t] for x, z in combinations(V, 2)
        for y, t in combinations(sorted(near[x] & near[z]), 2) if x < y
    ]
    w, rank = parity(E, Q, rim)
    stat = (len(V), len(E), len(Q), rank)
    print("Scale, vertices, induced edges, induced squares, rank", r, *stat)
    check(stat == {1: (55, 122, 117, 68), 2: (225, 478, 349, 254),
                   3: (511, 1066, 699, 556)}[r], "induced graph")
    if r == 3:
        def omitted(bits):
            value = Fraction(0)
            for i, j in combinations(range(n), 2):
                if not bits[i] and bits[j]:
                    a = 1 + i - sum(bits[:i]) + sum(bits[j+1:])
                    if a <= 14:
                        value += Fraction(1, max(a, 2))
            return value
        vals = []
        for x in V:
            if x not in rim:
                s = [bit(x, j) for j in range(n)]
                vals.append(omitted(s) + omitted(s[::-1]))
        print("Minimum omitted weight", min(vals))
        check(min(vals) >= 3, "omitted rank contribution")

    # The component with the parity bit records odd closed walks.
    R = {key(x, y) for x, y in pairs(rim)}
    full = (1 << (n*(n-1))) - 1
    def mask(x, y):
        value = full * w[key(x, y)]
        for p in range(n):
            a, b = height(x, p), height(y, p)
            if bit(x & y, p) and a != b:
                value ^= 1 << (p*(n-1) + min(a, b))
        return value
    adj = {x: [(y, w[key(x, y)], (x ^ y).bit_count(), mask(x, y))
               for y in sorted(near[x]) if key(x, y) not in R] for x in V}
    idx = {v: j for j, v in enumerate(rim)}
    prefix = [0]
    parity_prefix = [0]
    for x, y in pairs(rim):
        prefix.append(prefix[-1] ^ mask(x, y))
        parity_prefix.append(parity_prefix[-1] ^ w[key(x, y)])
    check(prefix[-1] == 0 and parity_prefix[-1] == 1, "rim projections")

    limit = {1: 2, 2: 9, 3: 21}[r]
    def distances(initial):
        dist = {v: 0 for v in initial}
        queue = deque(dist)
        while queue:
            x, b = queue.popleft()
            if dist[x, b] == limit:
                continue
            for y, e, _, _ in adj[x]:
                dest = (y, b ^ e)
                if dest not in dist:
                    dist[dest] = dist[x, b] + 1
                    queue.append(dest)
        return dist

    for v in V:
        check((v, 1) not in distances([(v, 0)]), "odd short closed walk")

    counts = Counter()
    maxima = Counter()
    for i, start in enumerate(rim):
        # A long closing arc is required exactly for this terminal parity.
        goals = {(rim[j], parity_prefix[i] ^ parity_prefix[j] ^ int(j-i < n))
                 for j in range(i+1, 2*n) if j-i != n}
        dist = distances(goals)
        seen = {start}
        def walk(x, b, length, area, hamming):
            if length + dist.get((x, b), limit+1) > limit:
                return
            if length and x in idx:
                if (x, b) in goals:
                    j = idx[x]
                    arc = max(j-i, 2*n-j+i)
                    tiles = (area ^ prefix[j]).bit_count()
                    value = 2*(tiles + arc) + hamming
                    check(value <= 58*length, "excursion inequality")
                    maxima[length] = max(maxima[length], value)
                    counts[length] += 1
                return
            for y, e, bits, change in adj[x]:
                if y not in seen:
                    seen.add(y)
                    walk(y, b ^ e, length+1, area ^ change, hamming + bits)
                    seen.remove(y)
        walk(start, 0, 0, prefix[i], 0)
    result = [(k, counts[k], maxima[k]) for k in sorted(counts)]
    print("Length, count, maximum score", result)
    expected = [(18, 26, 1014), (19, 97, 921), (20, 6038, 1020), (21, 50476, 1039)]
    check(result == (expected if r == 3 else []), "long closing arcs")


def transitions(weights):
    A = Fraction(87, 16)
    check(2 * (sum(Fraction(1, k) for k in [1, 1, 2, 6, 24, 120, 720])
               + Fraction(8, 7*5040)) < A, "exponential series")
    check(A*A < 32, "uniform bound")
    def upper(a, b):
        value = Fraction(0)
        while a < b:
            j = int(A*a - 4)
            z = min(b, (j+5)/A)
            check(z > a and j >= 6, "interval subdivision")
            value += (A*j+17) * (z/a-a/z) / 2
            a = z
        return value
    def distance_bound(r):
        return (upper(max(Fraction(2), 2*r/A), r)
                + (6*A+17) * max(0, 1-2*(r-2)/(r+2)))
    def near(k):
        return max(k, min(3*k, 21))
    w = [Fraction(a, 100000) for a in weights]
    check(len(w) == 45 and w[0] == 1 and w[-1] == 0, "end weights")
    horizontal, upward = [], []
    for d, (a, b) in enumerate(zip(w, w[1:]), 1):
        check(1 >= a >= b >= 0, "decreasing weights")
        r = Fraction(2+d)
        horizontal.append(2*(1-a)*upper(r, r+Fraction(1, 2)) + a*near(2*d+1))
        upward.append((1-a)*upper(r, r+1) + (a-b)*distance_bound(r+1)
                      + b*near(2*d+2))
    for name, values in [("same depth", horizontal), ("successive depths", upward)]:
        peak = max(values)
        print(name, "maximizing index", values.index(peak)+1,
              "floor of one million times maximum", peak*1000000//1)
        check(peak <= 32, "transition at " + name)


def obstruction(data):
    """Check the old boundary, then verify the size-32 excursion."""
    path = data["excursion"]
    ids = set(data["grids"])
    groups = data["corrections"]
    W = data["two"]
    changes = [[j for j in range(8) if bit(x ^ y, j)] for x, y in zip(path, path[1:])]
    check(changes == [[4], [5], [2, 4, 6], [1, 5, 7], [6], [7]], "groups")

    def edgelist(w):
        return {key(x, y) for x, y in pairs(w)}

    def boundary_set(quads):
        out = set()
        for q in quads:
            out ^= edgelist(q)
        return out

    check(
        boundary_set([W[q] for q in ids])
        == edgelist(path + [252]) ^ edgelist(boundary(8)),
        "chain on old squares",
    )
    for r in (4,):
        n = r * 8
        cells = subdivision(W, r)
        grids = [
            q
            for t, (q, mult) in enumerate(cells)
            if mult == 1 and (t // (r * r)) in ids
        ]
        # The correction arrays are indexed by group, and every square occurs twice.
        corrections = [
            q
            for t, (q, mult) in enumerate(cells[54 * r * r :])
            if mult == 2 and (t // (r * (r - 1) // 2)) in groups
        ]
        check(len(corrections) == 6 * r * (r - 1) // 2, "number of corrections")

        def word(x, y, a):
            return sum(
                ((1 << ((r - a) * bit(x, i) + a * bit(y, i))) - 1) << (r * i)
                for i in range(8)
            )

        walk = [word(x, y, a) for x, y in zip(path, path[1:]) for a in range(r)]
        walk += [(1 << n) - (1 << k) for k in range(3 * r, r, -1)]
        gamma = edgelist(walk)
        rim = edgelist(boundary(n))
        check(len(walk) == len(set(walk)) == 8 * r, "simple obstruction")
        check(boundary_set(grids + corrections) == gamma ^ rim, "obstruction boundary")
        check(len(gamma - rim) == 6 * r and len(rim - gamma) == 14 * r, "edge lengths")
        H = sum((x ^ y).bit_count() for x, y in gamma - rim)
        check(H == 10 * r, "Hamming sum")
        area = 0
        for p in range(n):
            g = sorted(height(x, p) for x, y in gamma if bit(x ^ y, p))
            expected = [[], [4 * r, 8 * r - 1], [4 * r, 8 * r - 1], []] + [
                [3 * r, 4 * r]
            ] * 4
            check(g == expected[p // r], "heights on obstruction")
            area += sum(b - a for a, b in zip(g[::2], g[1::2]))
        check(area == 12 * r * r - 2 * r, "strip area on obstruction")
        check(
            2 * (n * (n - 1) - area + 14 * r) + H == 2 * r * (52 * r + 13), "loss price"
        )
        print(
            "Excursion scale, area, cost per nonrim edge",
            r,
            area,
            Fraction(52 * r + 13, 6),
        )


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    certify(data)
    hull_contacts(data["two"])
    for r in (1, 2, 3):
        local(data["two"], r)
    transitions(data["weights"])
    obstruction(data)
    print("All finite certificates passed.")
