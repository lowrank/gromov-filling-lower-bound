"""Finite checks for coordinate areas in square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter, defaultdict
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


def masks(a, b, c):
    # The four bits in a coordinate plane refer to the bottom, right,
    # top and left triangles of the unit square, in this order.
    answer = 0
    for i, j in combinations(range(8), 2):
        s = {((x >> i) & 1) + 2 * ((x >> j) & 1) for x in (a, b, c)}
        answer <<= 4
        if len(s) == 3:
            answer |= (6, 12, 3, 9)[6 - sum(s)]
    return answer


def area4(path):
    m = 0
    for x, y in zip(path[1:], path[2:]):
        m ^= masks(path[0], x, y)
    return m.bit_count()


def star(V, N):
    ends = [28, 103, 179, 206]
    check(set(ends) == set(V) & N[86], "star neighbors")
    freq = [sum(x >> j & 1 for x in ends) for j in range(8)]
    check(sum(min(i, 4 - i) for i in freq) == 14, "star cut")

    def choice(x):
        neighbors = N[x] & set(V)
        check(bool(neighbors), "missing prescribed neighbor")
        for k in (1, 3):
            for coords in combinations(range(8), k):
                for bits in product(range(2), repeat=k):
                    if all(
                        sum((y >> i & 1) != b for i, b in zip(coords, bits)) <= k // 2
                        for y in neighbors
                    ):
                        return dict(zip(coords, bits))
        raise ValueError("no extension pattern")

    out = {x: choice(x) for x in range(256) if x not in V}
    check(Counter(map(len, out.values())) == {1: 180, 3: 21}, "choice counts")
    A = {x: [2 * (x >> i & 1) for i in range(8)] for x in V}
    for x, z in out.items():
        A[x] = [2 * z[i] if i in z else 1 for i in range(8)]
    check(
        max(sum(abs(a - b) for a, b in zip(A[x], A[y])) for x in A for y in N[x]) == 7,
        "star extension",
    )
    print("Eight-position Lipschitz constant is exactly 7/2.")


def finite(B, H, N, V, R, K, E, O):
    def dist(x, y):
        return max(abs(a - b) for a, b in zip(H[x], H[y]))

    check(Counter((x ^ y).bit_count() for x, y in E) == {1: 98, 3: 24}, "edge lengths")
    check(len([x for x in V if 255 - x in V]) == 16, "complementary count")
    check(area4(B) == 4 * 28, "rim area")
    check(max((x ^ y).bit_count() for x, y in E) == 3, "edge Hamming bound")
    check(all(dist(x, y) == 8 for x in V for y in V if x ^ y == 255), "antipodes")
    star(V, N)
    G = lists(V, E - R)
    counts = Counter()
    maxima = Counter()

    def record(P, cost, kind):
        parity = sum(key(x, y) in O for x, y in pairs(P)) % 2
        A = area4(P)
        loss = 112 - A if parity else A
        counts[kind, cost] += 1
        maxima[cost] = max(maxima[cost], loss)
        check(loss * 6 <= 4 * cost * 19, "path charge")

    def excursions(P):
        y = P[-1]
        if len(P) > 1 and y in B:
            i = B.index(y)
            gap = (i - B.index(P[0])) % 16
            if gap < 8 or (gap == 8 and P[0] < y):
                arc = [B[(i - j) % 16] for j in range(1, gap)]
                record(P + arc, len(P) - 1, "path")
            return
        if len(P) < 9:
            for z in G[y]:
                if z not in P:
                    excursions(P + [z])

    def cycles(P):
        if len(P) >= 4 and P[0] in G[P[-1]] and P[1] < P[-1]:
            record(P, len(P), "cycle")
        if len(P) < 8:
            for z in G[P[-1]]:
                if z > P[0] and z not in P:
                    cycles(P + [z])

    for x in B:
        excursions([x])
    for x in V:
        cycles([x])
    check(
        [counts["path", j] for j in range(2, 9)] == [5, 52, 92, 308, 710, 2209, 5847],
        "path counts",
    )
    check(
        [counts["cycle", j] for j in range(2, 9)] == [0, 0, 70, 0, 180, 0, 927],
        "cycle counts",
    )
    witness = [254, 238, 206, 154, 56, 120, 248, 252]
    check(
        all(key(x, y) in E for x, y in pairs(witness))
        and sum(key(x, y) in O for x, y in pairs(witness)) % 2 == 1
        and sum(key(x, y) not in R for x, y in pairs(witness)) == 6
        and area4(witness) == 36,
        "loss witness",
    )
    print("Non-rim lengths", *range(2, 9))
    for kind in ("path", "cycle"):
        print(kind, *[counts[kind, j] for j in range(2, 9)])
    print("Maximum losses times four", *[maxima[j] for j in range(2, 9)])
    check(
        [maxima[j] for j in range(2, 9)] == [4, 12, 36, 32, 76, 76, 88],
        "path loss table",
    )
    distances = {(x, y): dist(x, y) for x, y in product(V, repeat=2)}
    peak = count = 0
    for y in V:
        for x, z in product(G[y], repeat=2):
            if x == z:
                continue
            for u in V:
                if (
                    distances[x, u] <= 2
                    and distances[z, u] <= 2
                    and distances[y, u] <= 3
                ):
                    count += 1
                    peak = max(peak, area4([x, y, z, u]))
    print("Two contact edges, lists and maximum times four", count, peak)
    check(
        count == 6482 and peak == 58 and area4([154, 206, 231, 113]) == 58,
        "two contacts",
    )


def all_binary_areas():
    # Each of the seven nonconstant column types can be complemented.
    col = [1, 2, 4, 8, 3, 6, 5]
    for i, j in combinations(range(7), 2):
        P = [((col[i] >> k) & 1) + 2 * ((col[j] >> k) & 1) for k in range(4)]
        check(
            area4(P)
            == (
                4
                if (i, j) == (4, 5)
                else (
                    2
                    if (i, j) in {(0, 1), (1, 2), (2, 3), (0, 3)}
                    or (i < 4 and j in (4, 5))
                    or (i in (4, 5) and j == 6)
                    else 0
                )
            ),
            "column pair",
        )
    print("Column pair areas verified.")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    finite(*system(data))
    all_binary_areas()
    moving(data)
    for r in (1, 2, 3, 4, 6):
        subdivision(data["two"], r)
    print("All finite certificates passed.")
