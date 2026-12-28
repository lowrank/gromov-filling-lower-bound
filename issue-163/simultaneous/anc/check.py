"""Exact checks for simultaneous parity obstructions in square fillings.

Python 3.10 or later. Standard library only. No numerical optimization.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pairs(q):
    return zip(q, q[1:] + q[:1])


def height(n, x):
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

    H = [forms(height(8, x)) for x in range(256)]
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
    H = [[height(8, x) for x in t] for t in T]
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
    anchors(T, w)


def anchors(T, w):
    # Distinct sample points may use the same label. Test all adjacency links
    # in the two regimes and solve each parity system by propagating signs.
    V = intervals(T)
    for a, b, expected in [
        (2, 3, [45, 44, 47, 48, 44, 42, 45, 45, 47, 49, 47, 45, 45, 47, 45, 45]),
        (3, 2, [28, 23, 24, 28, 26, 23, 24, 24, 24, 27, 27, 22, 22, 27, 27, 28]),
    ]:
        C = [set() for _ in T]
        for i, j in combinations(range(len(T)), 2):
            if all(
                max(g - y, x - h) < a for (g, h, _, _), (x, y, _, _) in zip(V[i], V[j])
            ):
                C[i].add(j)
                C[j].add(i)
        counts = []
        for x, y in pairs(boundary(8)):
            A = set()
            for i, t in enumerate(T):
                U = [(x ^ v).bit_count() for v in t]
                W = [(y ^ v).bit_count() for v in t]
                if (
                    min(U) <= b
                    and min(W) <= b
                    and min(p + q for p, q in zip(U, W)) < 2 * b + 1
                ):
                    A.add(i)
            counts.append(len(A))
            values = {}
            for i in sorted(A):
                if i in values:
                    continue
                values[i] = 0
                todo = [i]
                while todo:
                    p = todo.pop()
                    for q in C[p] & A:
                        v = values[p] ^ w[p, q]
                        if q not in values:
                            values[q] = v
                            todo.append(q)
                        check(values[q] == v, "odd cycle close to boundary point")
        check(counts == expected, "boundary neighborhoods")
        edgecount = sum(map(len, C)) // 2
        check(edgecount == {2: 776, 3: 1794}[a], "edge count")
        print(
            "Threshold twice the distance, link count and neighborhood sizes",
            a,
            edgecount,
            counts,
        )


def subdivision(X, r):
    """Build all squares at a sample mesh and sum their sides directly."""
    n = 8 * r

    def word(F):
        vals = F + [n - F[0]]
        seq = [
            max(vals[j] - s, vals[j + 1] - (r - s)) for j in range(8) for s in range(r)
        ] + [vals[-1]]
        a = sum(1 << j for j in range(n) if seq[j] > seq[j + 1])
        check(height(n, a) == tuple(seq[:-1]), "interpolated word")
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
                all(abs(p - t) == 1 for p, t in zip(height(n, a), height(n, b))),
                "bad refined edge",
            )
            total[a, b] += copies
            total[b, a] -= copies

    for q in X:
        if not q[0].bit_count() % 2:
            q = q[1:] + q[:1]
        corners = [height(8, t) for t in q]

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


def sorting(n, marked, pivot=False):
    """Produce disjoint interleaved events or blocks with a common last label."""
    events = []
    order = list(range(n))

    def event(i, length):
        J = order[i : i + length]
        check(len(J) == length and J == sorted(J), "increasing event")
        events.append((sum(1 << v for v in order[:i]), J))
        order[i : i + length] = J[::-1]

    if not pivot:
        target = sum(marked, [])
        check(sorted(target) == list(range(n)), "partition")
        for j, t in enumerate(target):
            i = order.index(t)
            while i > j:
                event(i - 1, 2)
                i -= 1
    for I in marked:
        i = order.index(I[0])
        check(order[i : i + len(I)] == I, "wrong marked interval")
        event(i, len(I))
    for j in range(n):
        i = order.index(n - 1 - j)
        while i > j:
            event(i - 1, 2)
            i -= 1
    return events


def packing(n, marked, grids, pivot=False):
    events = sorting(n, marked, pivot)
    allpairs = set()
    support = set()
    total = Counter()
    area = 0
    # Check the order property for every pair of events in these examples
    # using only the fixed and the varying coordinate masks.
    mask = (1 << n) - 1
    earlier = [0] * n
    for base, I in events:
        active = sum(1 << v for v in I)
        # earlier[q] collects positions p larger than q that could have
        # been positive when q was not forced to one in the earlier event.
        for q in range(n):
            if (base | active) >> q & 1:
                check(not (earlier[q] & (mask ^ base)), "incompatible signs")
            if not (base >> q & 1):
                earlier[q] |= (base | active) & ~((1 << (q + 1)) - 1)
        for pair in combinations(I, 2):
            check(pair not in allpairs, "pair already reversed")
            allpairs.add(pair)
        squares = grids[len(I) // 8] if len(I) > 2 else [((0, 1, 3, 2), 2)]

        def embed(x):
            return base + sum(1 << j for t, j in enumerate(I) if x >> t & 1)

        for q, c in squares:
            f = tuple(map(embed, q))
            key = min(canonical(f), canonical(f[::-1]))
            check(key not in support, "repeated square")
            support.add(key)
            area += c
            for a, b in pairs(f):
                flips = [(a >> j) & 1 for j in I if (a ^ b) >> j & 1]
                check(
                    len(flips) % 2 == 1
                    and all(u != v for u, v in zip(flips, flips[1:])),
                    "edge label",
                )
                total[a, b] += c
                total[b, a] -= c
    for a, b in pairs(boundary(n)):
        total[a, b] -= 2
        total[b, a] += 2
    check(not any(total.values()), "wrong packed boundary")
    S = sum((len(I) // 8) ** 2 for I in marked)
    check(
        len(allpairs) == n * (n - 1) // 2 and area == n * (n - 1) - 2 * S,
        "mass formula",
    )
    print(
        "Positions, marked events, common pivot, area per turn, saving",
        n,
        len(marked),
        pivot,
        area // 2,
        S,
    )


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    moving(data)
    grids = {r: subdivision(data["two"], r) for r in (1, 2, 3, 4, 6)}
    packing(
        24, [list(range(0, 16, 2)), list(range(1, 16, 2)) + list(range(16, 24))], grids
    )
    packing(48, [list(range(i, 48, 3)) for i in (0, 1, 2)], grids)
    for k, r in [(2, 3), (3, 4), (4, 6)]:
        length = 8 * r - 1
        last = length * k
        marked = [
            list(range(j * length, (j + 1) * length)) + [last]
            for j in reversed(range(k))
        ]
        packing(last + 1, marked, grids, pivot=True)
    print("All finite certificates passed.")
