"""Exact checks for local parity and splitting costs in square fillings.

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


normals = [(0, 0, a, 0, 0, 0, b, 0) for a, b in [(1, 1), (1, -1), (-1, -1), (-1, 1)]]


def neighbors(T):
    V = intervals(T)
    C = [{i} for i in range(112)]

    def connect(i, j):
        C[i].add(j)
        C[j].add(i)

    for i, j in combinations(range(108), 2):
        if all(max(a - f, e - b) < 3 for (a, b, _, _), (e, f, _, _) in zip(V[i], V[j])):
            connect(i, j)
    for i, v in enumerate(normals):
        connect(108 + i, 108 + (i + 1) % 4)
        for j, t in enumerate(T):
            if max(dot(v, [a - 4 for a in height(8, x)]) for x in t) > 1:
                connect(108 + i, j)
    return C


def lower(r, w):
    # Lower support over a whole exterior half-space in centered coordinates.
    a = max(map(abs, r))
    return 4 * a if tuple(a * x for x in w) == r else float("-inf")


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
    H = [[tuple(a - 4 for a in height(8, x)) for x in t] for t in T]
    for u in tests:
        check(
            len(u) == k
            and all(len(row) == 8 and all(type(t) is int for t in row) for row in u),
            "separator",
        )
        m = sum(abs(x) for v in u for x in v)
        check(m > 0, "zero separator")
        v = [tuple(a - b for a, b in zip(u[i], u[i - 1])) for i in range(k)]
        L = [
            [min(dot(p, r) for p in t) for t in H] + [lower(r, w) for w in normals]
            for r in v
        ]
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
    check(sum(w[e] for e in pairs([108, 109, 110, 111])) % 2 == 1, "exterior parity")
    check(
        sum(map(len, C)) == 112 + 2 * 2019 and len(data["links"]) == 359, "link counts"
    )
    B = boundary(8)
    # Each selected label contains the entire coarse boundary edge.
    path = [next(i for i, t in enumerate(T) if a in t and b in t) for a, b in pairs(B)]
    check(sum(w[e] for e in pairs(path)) % 2 == 1, "boundary parity")
    print(
        "Triangles, links, odd links",
        len(T),
        (len(w) - len(C)) // 2,
        len(data["links"]),
    )
    for k, key in [(3, "triangles"), (4, "quadruples")]:
        Q = odd_lists(C, w, k)
        out = eliminate(T, Q, data[key], k)
        print(
            "Length, odd lists, tests, remaining", k, len(Q), len(data[key]), len(out)
        )
        check((len(Q), len(out)) == {3: (181, 0), 4: (14527, 252)}[k], "polygon tests")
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
    check(sizes == [252] * 8, "components")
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


def witness(data):
    X = data["two"]
    A = [q for q, f in zip(X, data["mask"]) if f == "1"]
    v = data["rim"] * 2
    D = [[108] + v[i : i + 3] for i in range(0, 8, 2)]
    check(len(data["mask"]) == 54 and len(A) == 25, "subchain")

    def sides(Q):
        m = Counter()
        for q in Q:
            for x, y in pairs(q):
                m[x, y] += 1
                m[y, x] -= 1
        return dict((a, b) for a, b in m.items() if b)

    B = boundary(8)
    check(sides(X) == sides([B, B]), "two turns")
    check(sides(A + D) == sides([B]), "one turn")
    print("Explicit split lengths", len(A) + 4, len(X) - len(A) + 4)
    return D


def columns(data, D):
    H = [height(8, i) for i in range(256)]
    P = [((v[2] - v[6] + 4) // 2, (v[2] + v[6] - 4) // 2) for v in H]
    interior = [min(p) > 0 and max(p) < 4 for p in P]
    adjacency = [
        {j for j, k in enumerate(H) if all(abs(x - y) == 1 for x, y in zip(h, k))}
        for h in H
    ]
    edges = sorted((x, y) for x, A in enumerate(adjacency) for y in A if x < y)

    def squares():
        for a, c in combinations(range(256), 2):
            for b, d in combinations(sorted(adjacency[a] & adjacency[c]), 2):
                if a < min(b, d):
                    yield (a, b, c, d)

    for q in data["two"] + D:
        check(
            len(set(q)) == 4 and all(y in adjacency[x] for x, y in pairs(q)),
            "base square",
        )
    for extended, exp in [(False, (2497, 33, 249259)), (True, (2809, 39, 271223))]:

        def selected(x, y):
            if interior[x] and interior[y]:
                return True
            return extended and (interior[x] or interior[y]) and min(*P[x], *P[y]) > 0

        E = [e for e in edges if selected(*e)]
        weight = [[0] * 256 for i in H]
        for j, (x, y) in enumerate(E, 1):
            weight[x][y] = weight[y][x] = 1 << j

        def col(q):
            a, b, c, d = q
            t = int({P[a], P[b], P[c], P[d]} == {(1, 1), (2, 1), (1, 2), (2, 2)})
            return t ^ weight[a][b] ^ weight[b][c] ^ weight[c][d] ^ weight[d][a]

        # Column reduction by highest pivot. Precompute the response to each pivot bit.
        basis = {}
        for q in data["two"]:
            z = col(q)
            while z:
                i = z.bit_length() - 1
                if i not in basis:
                    basis[i] = z
                    break
                z ^= basis[i]
        response = {}

        def reduce(z):
            out = z
            while z:
                bit = z & -z
                out ^= response.get(bit, 0)
                z ^= bit
            return out

        for i, z in sorted(basis.items()):
            response[1 << i] = reduce(z)
        check(all(reduce(col(q)) == 0 for q in data["two"]), "reduction")
        t = reduce(1)
        V = set()
        total = 0
        for q in squares():
            V.add(reduce(col(q)))
            total += 1
        V.discard(0)
        check(total == 293792, "square count")
        check((len(E) + 1, len(basis), len(V)) == exp, "finite table")
        check(t == 1 and t not in V and all((t ^ v) not in V for v in V), "at most two")
        print("Extended, squares, rows, rank, nonzero images", extended, total, *exp)
        if extended:
            # Each triple with sum t contains a vector with bit zero set.
            index = defaultdict(list)
            for v in V:
                z = v
                while z:
                    index[z & -z].append(v)
                    z ^= z & -z
            count = 0
            for x in index[1]:
                z = t ^ x
                choices = []
                while z:
                    m = z & -z
                    choices.append(index[m])
                    z ^= m
                for y in min(choices, key=len):
                    count += 1
                    check((t ^ x ^ y) not in V, "three")
            print("First vectors and pair tests", len(index[1]), count)


def dense(m, r):
    """Build the sorting by grouping intersections of rational lines."""
    from fractions import Fraction

    s = 8 * r
    n = s * m
    a, b = n // 4, 3 * n // 4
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
            and sum(t < a for t in G) == 2 * r
            and sum(t < b for t in G) == 6 * r,
            "two cuts",
        )
        U = sum(a <= t < b for t in order[:i])
        V = sum(t >= b for t in order[:i]) + sum(t < a for t in order[i + s :])
        patch = set(product(range(U, U + 4 * r), range(V, V + 4 * r)))
        check(areas.isdisjoint(patch), "overlap")
        areas.update(patch)
        marks += 1
        order[i : i + s] = G[::-1]
    for i in range(0, n, m):
        reverse(i, m)
    check(order == list(reversed(range(n))), "terminal order")
    T = n * (n - 1) // 2
    check(simple + marks * s * (s - 1) // 2 == T, "sorting area")
    check(marks == sum(max(0, m - (s - 1) * abs(d)) for d in range(-m, m + 1)), "marks")
    print(
        "Positions, marks, ordinary steps, area per turn",
        n,
        marks,
        simple,
        T - marks * r * r,
    )
    if (m, r) == (70, 1):
        check((marks, T - marks, T + 3 * marks) == (700, 155820, 158620), "example")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    moving(data)
    D = witness(data)
    columns(data, D)
    for r in (1, 2, 3, 5, 8):
        subdivision(data["two"], r)
    dense(70, 1)
    dense(16, 2)
    print("All finite certificates passed.")
