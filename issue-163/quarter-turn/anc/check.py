"""Exact certificates for one and several turns and for the moving four points.

Run with Python 3.10 or later. Only the standard library is used.
No optimization, floating point arithmetic or network access is needed.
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


def graph(n):
    H = [height(n, x) for x in range(1 << n)]
    adj = [set() for _ in H]
    E = []
    for i, j in combinations(range(len(H)), 2):
        if all(abs(a - b) == 1 for a, b in zip(H[i], H[j])):
            adj[i].add(j)
            adj[j].add(i)
            E.append((i, j) if H[i][0] < H[j][0] else (j, i))
    E.sort(key=lambda e: (H[e[0]][0], *e))
    return E, adj


def boundary(n):
    return [(1 << i) - 1 for i in range(n)] + [(1 << n) - (1 << i) for i in range(n)]


def rot(n, x):
    return (x << 1) % (1 << n) + 1 - (x >> (n - 1))


def rev(n, x):
    return int(format(x, "0%db" % n)[::-1], 2)


def orbit(n, q):
    q = tuple(q)
    for _ in range(2 * n):
        yield q
        yield tuple(rev(n, x) for x in q[::-1])
        q = tuple(rot(n, x) for x in q)


def canonical(q):
    i = q.index(min(q))
    return tuple(q[i:] + q[:i])


def edgesums(n, adj, chain, degree):
    total = Counter()

    def add(q, v):
        for x, y in pairs(q):
            check(0 <= x < len(adj) and y in adj[x], "nonedge")
            if x < y:
                total[x, y] += v
            else:
                total[y, x] -= v

    mass = 0
    for q, v in chain:
        check(
            len(set(q)) == len(q) == 4 and type(v) is int, "bad square or coefficient"
        )
        mass += abs(v)
        add(q, v)
    add(boundary(n), -degree)
    check(not any(total.values()), "incorrect boundary")
    return mass


def bases(n, E):
    labels = {}
    seeds = []
    for e in E:
        if e in labels:
            continue
        T = set(orbit(n, e))
        U = {(b, a) for a, b in T}
        if T & U:
            for t in T | U:
                labels[t] = (0, 0)
        else:
            for t in T:
                labels[t] = (len(seeds), 1)
            for t in U:
                labels[t] = (len(seeds), -1)
            seeds.append(e)
    return seeds, labels


def squares(adj):
    for a, c in combinations([x for x in range(len(adj)) if x.bit_count() % 2 == 0], 2):
        for b, d in combinations(adj[a] & adj[c], 2):
            yield (a, b, c, d)


def score(w, q):
    a, b, c, d = q
    return w[a, b] + w[b, c] + w[c, d] + w[d, a]


def peeling(n, E, adj, data):
    seeds, labels = bases(n, E)

    def weight(h):
        check(len(h) == len(seeds) and all(type(x) is int for x in h), "bad test")
        return {e: h[i] * s for e, (i, s) in labels.items()}

    bound, cap = {8: (27, 224), 9: (34, 80)}[n]
    rows = data["peel" + str(n)]
    w = weight(rows[0])
    u = weight(data["center"]) if n == 8 else None

    def target(w):
        return sum(w[e] for e in pairs(boundary(n)))

    level = target(w) - (bound - 1) * cap
    check(level > 0, "initial test must exclude zero")
    left = []
    tight = []
    count = mx = mu = 0
    for q in squares(adj):
        count += 1
        t = score(w, q)
        mx = max(mx, abs(t))
        if abs(t) >= level:
            left.append(q if t > 0 else q[::-1])
        if u is not None:
            f = score(u, q)
            mu = max(mu, abs(f))
            if abs(f) == 224:
                tight.append(canonical(q if f > 0 else q[::-1]))
    check(mx == cap and target(w) == {8: 5968, 9: 2718}[n], "first maximum")
    print(
        "Graph, edges, free orbits, oriented squares", n, len(E), len(seeds), 2 * count
    )
    print("Boundary, peak, threshold, survivors", target(w), mx, level, len(left))
    for h in rows[1:]:
        w = weight(h)
        vals = [score(w, q) for q in left]
        mx = max([0] + vals)
        level = target(w) - (bound - 1) * mx
        left = [q for q, z in zip(left, vals) if z >= level]
        print(" ", target(w), mx, level, len(left))
    check(not left, "elimination incomplete")
    if n == 8:
        check(
            target(u) == 5968 and mu == 224 and len(tight) == len(set(tight)) == 416,
            "tight set",
        )
        return sorted(tight)


def degrees(E, adj, F, data):
    used = {tuple(sorted(e)) for q in F for e in pairs(q)}
    J = [(a, b) for a, b in E if tuple(sorted((a, b))) in used]
    check(len(J) == 528, "tight edges")
    reps = [(24, 42, 142, 28), (24, 42, 142, 140)]
    special = {canonical(g) for q in reps for g in orbit(8, q)}
    check(len(special) == 64 and special <= set(F), "special faces")
    for i, h in enumerate(data["orbits"]):
        check(len(h) == len(J) and all(type(x) is int for x in h), "edge list")
        w = dict(zip(J, h))
        w.update({(b, a): -k for (a, b), k in zip(J, h)})
        check(sum(w[e] for e in pairs(boundary(8))) == [1, 2, 2][i], "orbit boundary")
        if i == 0:
            check(all(score(w, q) == 14 * (q in special) for q in F), "special mass")
        else:
            check(
                all(score(w, q) >= 0 for q in F) and score(w, reps[i - 1]) == 35,
                "orbit cap",
            )
    unit = [(q, 1) for q in data["two"]]
    check(len(unit) == len({canonical(q) for q, v in unit}) == 54, "two turns")
    check(edgesums(8, adj, unit, 2) == 54, "two-turn mass")
    check(edgesums(8, adj, [(q, 1) for q in data["three"]], 3) == 80, "three turns")

    def decode(row):
        check(len(row) == 416, "tight coefficients")
        return list(zip(F, map(int, row)))

    for d, m in [(16, 427), (32, 853), (42, 1119)]:
        t, z = data["positive"][str(d)]
        X = decode(t) + [(q[:4], q[4]) for q in z]
        check(edgesums(8, adj, X, d) == m, "degree " + str(d))
    U, V = map(decode, data["split"])
    q = (20, 49, 40, 140)
    check(q not in F and canonical(q[::-1]) not in F, "extra square")
    for X, s in [(U, 1), (V, -1)]:
        check(edgesums(8, adj, X + [(q, s)], 14) == 374, "degree fourteen")
    check(edgesums(8, adj, U + V, 28) == 746, "degree twenty-eight")
    floorcost = lambda d: (373 * d + 13) // 14
    costs = [0] + [10**6] * 57
    for d in range(1, 58):
        costs[d] = min(
            costs[d - e] + v
            for e, v in [
                (1, 28),
                (2, 54),
                (3, 80),
                (16, 427),
                (28, 746),
                (32, 853),
                (42, 1119),
            ]
            if d >= e
        )
    exceptions = {1, 4, 7, 10, 13, 14, 17, 20, 23, 26, 29}
    check(
        all(costs[d] == floorcost(d) + (d in exceptions) for d in range(1, 58)),
        "residues",
    )
    print("Tight faces, edges and distinguished faces", len(F), len(J), len(special))
    print("All degree witnesses and residues checked")


def nine(adj, data):
    for key, d, m in [("nine", 80, 2718), ("symmetric", 1, 35)]:
        z = data[key]
        check(all(q[4] > 0 for q in z), "positive multiplicities")
        X = [(p, q[4]) for q in z for p in orbit(9, q[:4])]
        check(edgesums(9, adj, X, d * 36) == m * 36, "orbit sum for " + key)
        print(
            "Nine coordinates, orbit representatives, degree, cost",
            len(z),
            36 * d,
            36 * m,
        )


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


def moving(data, adj):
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
    repair(data, adj, T, w)


def repair(data, adj, T, w):
    X = data["two"]
    K = defaultdict(set)
    for q in X:
        for a, b in pairs(q):
            K[a].add(b)
            K[b].add(a)
    label = {a: next(i for i, t in enumerate(T) if a in t) for a in K}

    def parity(q):
        return sum(w[label[a], label[b]] for a, b in pairs(q)) % 2

    check(parity(boundary(8)) == 1 and all(not parity(q) for q in X), "parity on edges")
    check(len(K) == 55 and sum(map(len, K.values())) == 216, "support graph")
    short = Counter()

    def visit(q):
        if len(q) in (4, 6, 8) and q[-1] in K[q[0]]:

            def chord(j):
                return q[(j + 3) % 8] in adj[q[j]]

            if len(q) < 8 or (chord(0) and any(chord(j) for j in (3, 4, 5))):
                short[len(q)] += 1
                check(not parity(q), "short or dissectible odd cycle")
        if len(q) < 8:
            for a in K[q[-1]]:
                if a not in q:
                    visit(q + [a])

    for a in K:
        visit([a])
    v = data["subchain"]
    check(set(v) == {"0", "1"} and len(v) == 54, "subchain")
    L = [56, 60, 124, 252, 236, 204, 206, 154] * 2
    fan = [[108] + L[i : i + 3] for i in range(0, 8, 2)]
    costs = []
    for a, s in [("1", 1), ("0", -1)]:
        Y = [(q, 1) for q, b in zip(X, v) if a == b] + [(q, s) for q in fan]
        costs.append(edgesums(8, adj, Y, 1))
    check(costs == [29, 33], "cost of the split")
    print("Rooted walks tested", sorted(short.items()), "split costs", costs)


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
    oriented = set()

    def square(q, copies=1):
        check(len(set(q)) == 4, "degenerate refined face")
        u = canonical(q)
        check(
            u not in oriented and canonical(q[::-1]) not in oriented, "coincident cells"
        )
        oriented.add(u)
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


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    for n in (8, 9):
        E, A = graph(n)
        F = peeling(n, E, A, data)
        if n == 8:
            degrees(E, A, F, data)
            moving(data, A)
        else:
            nine(A, data)
    for r in (1, 2, 3, 5, 8):
        subdivision(data["two"], r)
    print("All finite certificates passed.")
