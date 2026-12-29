"""Finite checks for Level cycles and the cost of splitting square fillings.

Python 3.10 or newer, standard library only. All tests are exact.
"""

from collections import Counter, defaultdict
from math import factorial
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


def metric_test(points, dist):
    # Each point and each cumulative length is specified at levels 0 and 1.
    sizes = len(points)

    def check_arc(a, b, h):
        # One signed coordinate or the average of two.
        vectors = list(zip(*h))
        vectors.extend(tuple(-z for z in v) for v in list(vectors))
        for arc in (a, b):
            if any(all(x >= y for x, y in zip(v, arc)) for v in vectors):
                return 1
        for arc in (a, b):
            if any(
                all(x + y >= 2 * z for x, y, z in zip(v, w, arc))
                for v, w in combinations(vectors, 2)
            ):
                return 2
        raise ValueError("arc metric")

    totals = Counter()
    for i, k in combinations(range(sizes), 2):
        a, b, h = [], [], []
        for t, u, v in product(range(2), repeat=3):
            d = dist[k + v][t] - dist[i + u][t]
            a.append(d)
            b.append(dist[-1][t] - d)
            x, y = points[(i + u) % sizes][t], points[(k + v) % sizes][t]
            h.append(tuple(m - n for m, n in zip(vector(8, y), vector(8, x))))
        case = 0 if max(a) == 0 or max(b) == 0 else check_arc(a, b, h)
        totals[case] += 1
    return [totals[t] for t in range(3)]


def level_test(W, tests):
    check(len(tests) == len({f for f, j, k, b in tests}) == 20, "distinct tested faces")
    for f, j, k, b in tests:
        z = [(bit(x, j), bit(x, k)) for x in W[f]]
        check(
            len(set(z)) == 4
            and all(sum(t != u for t, u in zip(x, y)) == 1 for x, y in pairs(z)),
            "projection onto full square",
        )
    signs = {}
    for j in range(8):
        active = {f for f, u, v, _ in tests if j in (u, v)}

        def order(edge):
            return tuple(sorted(edge, key=lambda x: bit(x, j)))

        incidences = defaultdict(list)
        for f, q in enumerate(W):
            sides_j = [order((x, y)) for x, y in pairs(q) if bit(x ^ y, j)]
            check(len(sides_j) in (0, 2), "sides changing a given bit")
            for a, b in pairs(sides_j):
                incidences[a].append((f, b))
        check(all(len(z) == 2 for z in incidences.values()), "level valence")
        entry = ((1 << j) - 1, (2 << j) - 1)
        end = 255 ^ entry[1], 255 ^ entry[0]
        points = []
        dist = [(0, 0)]
        edge = entry
        prev = -1
        seen = set()
        label = 0
        while edge not in seen:
            seen.add(edge)
            face, nxt = min((f, z) for f, z in incidences[edge] if f != prev)
            signs[j, face] = label
            a, b, c, d = W[face]
            if not a.bit_count() % 2:
                a, b, c, d = b, c, d, a
            section = [edge]
            if bit(a ^ c, j):
                section.append(order((a, c)))
            section.append(nxt)
            for l, r in zip(section, section[1:]):
                points.append(l)
                # At levels 0 and 1 the transverse bit change is read off directly.
                if face in active:
                    other = next(
                        v if u == j else u for f, u, v, _ in tests if f == face
                    )
                    amount = tuple(bit(s ^ t, other) for s, t in zip(l, r))
                else:
                    amount = (0, 0)
                dist.append(tuple(u + v for u, v in zip(dist[-1], amount)))
            prev, edge = face, nxt
            if edge == end:
                label = 1
        check(
            edge == entry and len(seen) == len(incidences) and label,
            "one cycle with both rim sides",
        )
        check(dist[-1] == (len(active),) * 2, "circumference")
        print(
            "Group, vertices, segments, paid length, metric tests",
            j,
            len(seen),
            len(points),
            len(active),
            metric_test(points, dist),
        )
    check(all(signs[j, q] ^ signs[k, q] == e for q, j, k, e in tests), "signs")
    counts = Counter(
        sum(bit(m, j) ^ bit(m, k) ^ e for q, j, k, e in tests) for m in range(128)
    )
    check(
        counts == {7: 12, 8: 16, 9: 20, 10: 32, 11: 20, 12: 16, 13: 12},
        "forced disagreements",
    )
    print("Signed comparisons", sorted(counts.items()))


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


def short_paths(cells, n):
    B = boundary(n)
    Q = [q for q, _ in cells]
    E = {key(x, y) for q in Q for x, y in pairs(q)}
    V = sorted({x for q in Q for x in q})
    w, rank = parity(E, Q, B)
    ind = sorted(
        (x, y)
        for x, y in combinations(V, 2)
        if all(abs(s - t) == 1 for s, t in zip(vector(n, x), vector(n, y)))
    )
    check(all((x ^ y).bit_count() <= 3 for x, y in ind), "terminal changes")
    nbr = {x: {y for y in V if key(x, y) in E} for x in V}
    cycles = {
        frozenset(key(a, b) for a, b in pairs((x, y, z, t)))
        for x, z in combinations(V, 2)
        for y, t in combinations(nbr[x] & nbr[z], 2)
    }
    check(
        cycles == {frozenset(key(a, b) for a, b in pairs(q)) for q in Q},
        "no extra squares",
    )
    print(
        "Scale, vertex, edge, induced, square, rank",
        n // 8,
        len(V),
        len(E),
        len(ind),
        len(Q),
        rank,
    )

    # A parity-one edge is encoded by complementing its strip bitset.
    full = (1 << (n * (n - 1))) - 1

    def edge(x, y):
        u = full if w[key(x, y)] else 0
        for p in range(n):
            if bit(x & y, p) and height(x, p) != height(y, p):
                u ^= 1 << (p * (n - 1) + min(height(x, p), height(y, p)))
        return u

    R = {key(x, y) for x, y in pairs(B)}
    mask = [0]
    signs = [0]
    for x, y in pairs(B):
        mask.append(mask[-1] ^ edge(x, y))
        signs.append(signs[-1] ^ w[key(x, y)])
    check(not mask[-1] and signs[-1] == 1, "rim strip")
    words = B + sorted(set(V) - set(B))
    idx = {x: i for i, x in enumerate(words)}
    adj = [
        [
            (idx[y], edge(x, y), w[key(x, y)], (x ^ y).bit_count())
            for y in nbr[x]
            if key(x, y) not in R
        ]
        for x in words
    ]
    depth = 4 if n == 8 else 15
    m = 2 * n
    seen = [False] * len(V)
    counts = Counter()
    maximum = Counter()

    def visit(v, k, a, t, h):
        if k == depth:
            return
        for u, g, s, l in adj[v]:
            z = k + 1
            if u < m or u == start:
                if u == start:
                    if z < 4 or second >= v:
                        continue
                    p = t ^ s
                    size = m * p
                    area = a ^ g
                    kind = "cycle"
                elif start < u:
                    p = t ^ s ^ signs[start] ^ signs[u]
                    size = m - u + start if p else u - start
                    area = a ^ g ^ mask[start] ^ mask[u]
                    kind = "arc"
                else:
                    continue
                # The even closure has strip bitset 'area'.
                score = 2 * (area.bit_count() + size) + h + l
                if score > 39 * z:
                    raise ValueError(("short path", start, z, score))
                counts[kind, z] += 1
                maximum[kind, z] = max(maximum[kind, z], score)
            elif not seen[u] and (start < m or u > start):
                seen[u] = True
                visit(u, z, a ^ g, t ^ s, h + l)
                seen[u] = False

    for start in range(len(V)):
        seen[start] = True
        for second, g, s, l in adj[start]:
            if second < m or (start >= m and second < start):
                continue
            seen[second] = True
            visit(second, 1, g, s, l)
            seen[second] = False
        seen[start] = False
    print("Paths and cycles with twice their largest cost")
    for k in sorted(counts):
        print(*k, counts[k], maximum[k])
    return V


def harmonic(j):
    h = Fraction(1)
    a = j
    while h > Fraction(1, a):
        h -= Fraction(1, a)
        a += 1
    return a - 1 + a * h


def extension_checks(sets):
    A = Fraction(87, 16)
    delta = Fraction(29, 50)
    L = Fraction(163, 5)
    upper = sum(Fraction(1, factorial(i)) for i in range(7)) + Fraction(
        8, 7 * factorial(7)
    )
    check(2 * upper < A and delta * upper < 1 + delta, "exponential")
    Z = {j: harmonic(j) for j in range(2, 11)}
    check(int(A * (1 + delta) - 2 * delta) == 7, "first interior index")
    vals = {
        j: (2 * Z[j] + 15) / max(1 + delta, (j + 2 * delta) / A) for j in range(7, 11)
    }
    check(max(vals.values()) <= L, "small indices")
    tail = A * A + (13 - 2 * A * delta) * A / (11 + 2 * delta)
    check(tail <= L, "large indices")
    check(A * A + 3 < L, "free steps")
    print("Interior density maximum, tail", max(vals.values()), tail)
    weights = {}
    for j in range(2, 8):
        a = delta if j == 2 else (j + 2 * delta) / A
        b = min(delta + 1, (j + 1 + 2 * delta) / A)
        check(b > a, "intervals")
        weights[j] = (b / a - a / b) / 2
    easy = sum((2 * Z[j] + 3) * w for j, w in weights.items())
    check(easy < 26, "ordinary or free step at a terminal")
    print("Ordinary and free terminal bound", easy)

    def theta(j, a):
        return min(Fraction(1, 2), min(1, max(0, Z[j] + 1 - a)) * Fraction(1, a))

    for n, V in sets:
        B = boundary(n)

        def total(x):
            price = 0
            inversion = []
            for a, b in combinations(range(n), 2):
                if not bit(x, a) and bit(x, b):
                    f = (
                        1
                        + sum(1 - bit(x, t) for t in range(a))
                        + sum(bit(x, t) for t in range(b + 1, n))
                    )
                    inversion.append(f)
            for j, w in weights.items():
                change = 0
                for y in B:
                    if (x ^ y).bit_count() <= j:
                        change |= x ^ y
                value = (
                    2 * Z[j]
                    - 1
                    - 2 * sum(theta(j, k) for k in inversion)
                    + Fraction(n + change.bit_count(), 2)
                )
                check(value >= 0, "density sign")
                price += value * w
            return price

        def rev(x):
            return sum(bit(x, p) << (n - 1 - p) for p in range(n))

        peak, x = max(((total(x) + total(rev(x))) / 2, x) for x in V if x not in B)
        check(peak < 26, "private terminal bound")
        print(
            "Private terminal size, upper bound rounded up in thousandths, witness",
            n,
            -((-peak * 1000) // 1),
            x,
        )


def obstruction(data):
    """Check the old boundary, then test the explicit formulas at several scales."""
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
    for r in [1, 2, 3, 4, 6]:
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
    X = data["two"]
    V = certify(data)
    hull_contacts(X)
    level_test(X, data["tests"])
    obstruction(data)
    sets = [(8 * r, short_paths(subdivision(X, r), 8 * r)) for r in (1, 2)]
    extension_checks(sets)
    tests = [test_sorting(5, moves, V) for moves in all_sortings(list(range(5)))]
    check(len(tests) == 768, "sorting count")
    print("Five positions, sortings and pair tests", len(tests), sum(tests))
    print("Two overlapping steps, pair tests", test_sorting(15, overlap(), V))
    cycle_test()
    prefix_test()
    grid_tests(X)
    print("All finite certificates passed.")
