"""Exact checks for Adaptive matchings and face ranges in square fillings.
Python 3.10 or later. All certificates are verified using the standard library.
"""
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



def measured(W):
    # Projection of the square onto two bits is a symmetry.
    A = []
    for q, face in enumerate(W):
        for j, k in combinations(range(8), 2):
            P = [(bit(w, j), bit(w, k)) for w in face]
            if len(set(P)) == 4 and all(
                (x != u) + (y != v) == 1 for (x, y), (u, v) in pairs(P)
            ):
                if q not in (21, 45):
                    A.append((q, j, k))
    A.extend([(21, 0, 1), (21, 3, 7), (45, 0, 4), (45, 2, 5), (45, 3, 6)])
    check(len(A) == 55 and len({q for q, j, k in A}) == 52, "measured passages")
    for q, j, k in A:
        P = [(bit(w, j), bit(w, k)) for w in W[q]]
        check(len(set(P)) == 4 and all(
            (x != u) + (y != v) == 1 for (x, y), (u, v) in pairs(P)
        ), "square projection")
    return A


def cycle(W, A, j):
    incidence = defaultdict(list)
    through = {}
    def crossing(x, y):
        return (y, x) if bit(x, j) else (x, y)
    for q, face in enumerate(W):
        sides_j = [crossing(x, y) for x, y in pairs(face) if bit(x ^ y, j)]
        if sides_j:
            check(len(sides_j) == 2, "single passage")
            through[q] = sides_j
            for e in sides_j:
                incidence[e].append(q)
    check(all(len(a) == 2 for a in incidence.values()), "valence")
    start = ((1 << j) - 1, (2 << j) - 1)
    end = tuple(255 - x for x in start[::-1])
    tests = {q: (i, u ^ v ^ j) for i, (q, u, v) in enumerate(A) if j in (u, v)}
    check(len(tests) == sum(j in t[1:] for t in A), "disjoint tests")
    n = len(tests)
    e = start
    q = min(incidence[e])
    seq, segs, seen = [], [], set()
    sign = 0
    while True:
        check(q not in seen, "repeated passage")
        seen.add(q)
        if e == end:
            sign = 1
        f, = [z for z in through[q] if z != e]
        a, b, c, d = W[q]
        if a.bit_count() % 2 == 0:
            a, b, c, d = b, c, d, a
        ordinary = len({p for p in range(8) if bit((a ^ b) | (a ^ c) | (a ^ d), p)}) == 2
        cut = [e]
        if ordinary:
            check(all(bit(a, p) + bit(c, p) == bit(b, p) + bit(d, p)
                      for p in range(8)), "affine square")
        elif bit(a ^ c, j):
            cut.append(crossing(a, c))
        cut.append(f)
        s = t = len(seq) % n
        k = None
        if q in tests:
            i, k = tests[q]
            seq.append((i, sign))
            t = (s + 1) % n
            check(not bit(e[0] ^ e[1], k) and not bit(f[0] ^ f[1], k)
                  and bit(e[0] ^ f[0], k), "full transverse passage")
        for u, v in zip(cut, cut[1:]):
            segs.append((q, s, t, k, bit(e[0], k) if k is not None else 0, u, v))
        e = f
        if e == start:
            break
        q, = [v for v in incidence[e] if v != q]
    check(seen == through.keys() and sign and len(seq) == n, "one cycle")
    return seq, segs


M = 128


def read_table(line, n):
    check(len(line) == n * (n - 1), "table length")
    G = [[0] * n for _ in range(n)]
    for z, (i, k) in enumerate(combinations(range(n), 2)):
        G[i][k] = G[k][i] = int(line[2*z:2*z+2], 32)
    for i in range(n):
        check(G[i][i-1] <= M, "neighbor cost")
        for j in range(n):
            check(0 <= G[i][j] <= 7 * M, "diameter")
            for k in range(n):
                check(G[i][j] <= G[i][k] + G[k][j], "triangle")
    return G


def points(segment, h):
    # Coordinates, transverse progress and heights are multiplied by eight.
    _, s, t, k, reverse, u, v = segment
    def heights(e):
        return tuple((8-h)*a + h*b for a, b in zip(vector(8, e[0]), vector(8, e[1])))
    X, Y = heights(u), heights(v)
    if s == t:
        return [(0, X), (0, Y)]
    def progress(e):
        return (8-h)*(bit(e[0], k) ^ reverse) + h*(bit(e[1], k) ^ reverse)
    l, r = progress(u), progress(v)
    check(0 <= l <= r <= 8, "ordered segment")
    if l == r:
        check(X == Y, "collapsed segment")
        return [(l, X)]
    check(all((x-y) % (r-l) == 0 for x, y in zip(X, Y)), "integral slopes")
    return [(z, tuple(x + (z-l)*((y-x)//(r-l)) for x, y in zip(X, Y)))
            for z in sorted({0, h, 8-h, 8}) if l <= z <= r]


def combination(rows):
    # Each row consists of the 16 signed forms minus the cost.
    if any(min(col) >= 0 for col in zip(*rows)):
        return 1
    rows = sorted(set(rows))
    if any(all(row[i] + row[k] >= 0 for row in rows)
           for i, k in combinations(range(16), 2)):
        return 2
    # Find nonnegative weights w with sum w <= 1 and
    # (K + row).w >= K for every row. Verify the resulting witness directly.
    n = len(rows)
    K = 1 + max(abs(a) for row in rows for a in row)
    basic = list(range(n, n+16))
    tab = [[Fraction(K + row[i]) for row in rows]
           + [Fraction(int(k == i)) for k in range(16)] + [Fraction(K)]
           for i in range(16)]
    tab.append([Fraction(-1)]*n + [Fraction(0)]*17)
    while min(tab[-1][:-1]) < 0:
        j = next(i for i, x in enumerate(tab[-1]) if x < 0)
        i = min((k for k in range(16) if tab[k][j] > 0),
                key=lambda k: (tab[k][-1]/tab[k][j], basic[k]))
        basic[i] = j
        tab[i] = [a/tab[i][j] for a in tab[i]]
        for k in range(17):
            if k != i and tab[k][j]:
                tab[k] = [a - tab[k][j]*b for a, b in zip(tab[k], tab[i])]
    w = tab[-1][n:-1]
    check(min(w) >= 0 and sum(w) > 0, "convex weights")
    check(all(sum(x*a for x, a in zip(row, w)) >= 0 for row in rows),
          "convex certificate")
    return 3


def interpolation(segs, G, h):
    counts = Counter()
    P = {s: [points(s, h), points(s, h+1)] for s in segs}
    for s, t in combinations(segs, 2):
        if s[0] == t[0]:
            continue
        cuts = (0, 1) if s[1] != s[2] and t[1] != t[2] else (0,)
        a, b, c, d = [G[i][j] for i in s[1:3] for j in t[1:3]]
        for opposite, flip in product(cuts, repeat=2):
            rows = []
            for A, B in zip(P[s], P[t]):
                for (x, X), (y, Y) in product(A, B):
                    if len(cuts) > 1 and (x - (8-y if opposite else y))*(1 if flip else -1) < 0:
                        continue
                    z = max(0, x+y-8) if opposite else min(x, y)
                    price = (8-x-y+z)*a + (y-z)*b + (x-z)*c + z*d
                    rows.append(tuple(sign*M*(u-v) - price for sign in (1, -1)
                                      for u, v in zip(X, Y)))
            if rows:
                counts[combination(rows)] += 1
    return counts


def profiles():
    def multiply(a, b):
        z = 0
        while a:
            if a & 1:
                z ^= b
            a //= 2
            b = (2*b) ^ (11 if b >= 4 else 0)
        return z
    T = [tuple(x ^ multiply(j, y) for j in range(8)) for x, y in product(range(8), repeat=2)]
    for i, k in combinations(range(8), 2):
        check(len({(t[i], t[k]) for t in T}) == 64, "pairwise independence")
    return T


def geometry(W, data):
    A = measured(W)
    S = [cycle(W, A, j) for j in range(8)]
    G = []
    counts = Counter()
    for j, (seq, segs) in enumerate(S):
        G.append([read_table(row, len(seq)) for row in data["tables"][j]])
        check(len(G[-1]) == 8, "eight intervals")
        for h, matrix in enumerate(G[-1]):
            counts.update(interpolation(segs, matrix, h))
    print("Passages and segments", [(len(a), len(b)) for a, b in S])
    print("Single, double, other convex witnesses", sorted(counts.items()))
    check(sum(counts.values()) == 34672, "interpolation cases")
    return A, [a for a, b in S], G


def prefix_table(G, seq, order):
    n = len(seq)
    N = 1 << n
    # Encode the cyclic word, with its bit at position i on the arc i -> i+1.
    sign = sum(s << j for j, (k, s) in enumerate(seq))
    index = {k: j for j, (k, s) in enumerate(seq)}
    words = [sign]
    for k in order:
        if k in index:
            v = 1 << index[k]
            words = [u for w in words for u in (w, w ^ v)]
    check(len(words) == N, "word permutation")
    cost = [0] * N
    for mask in range(1, N):
        if mask.bit_count() % 2:
            continue
        b = mask & -mask
        left = mask ^ b
        row = G[b.bit_length()-1]
        m = left
        z = 1000000
        while m:
            t = m & -m
            z = min(z, row[t.bit_length()-1] + cost[left ^ t])
            m ^= t
        cost[mask] = z
    table = [0] * N + [
        cost[w ^ (((w << 1) | (w >> (n-1))) & (N-1))] for w in words
    ]
    for i in range(N-1, 0, -1):
        table[i] = min(table[2*i], table[2*i+1])
    return table


def least(T, order):
    # Both cyclic words touched by a test change their last assigned bit together.
    loc = [1] * 8
    best = 10**6
    def visit(i, total):
        nonlocal best
        if i == 55:
            best = min(total, best)
            return
        u, v = order[i]
        A, B = T[u], T[v]
        a, b = loc[u], loc[v]
        rest = total - A[a] - B[b]
        c, d = 2*a, 2*b
        left = rest + A[c] + B[d]
        right = rest + A[c+1] + B[d+1]
        if i and left < right and left < best:
            loc[u], loc[v] = c, d
            visit(i+1, left)
        if right < best:
            loc[u], loc[v] = c+1, d+1
            visit(i+1, right)
        if i and left >= right and left < best:
            loc[u], loc[v] = c, d
            visit(i+1, left)
        loc[u], loc[v] = a, b
    visit(0, sum(t[1] for t in T))
    return best


def price(A, seq, G, data):
    order = data["order"]
    check(sorted(order) == list(range(55)), "test order")
    incidences = [A[k][1:] for k in order]
    tables = [[prefix_table(g, seq[j], order) for g in L] for j, L in enumerate(G)]
    costs = []
    for t in profiles():
        costs.append(least([tables[j][u] for j, u in enumerate(t)], incidences))
    print("Minima in units of 1/128")
    for i in range(0, 64, 8):
        print(*costs[i:i+8])
    check(costs == data["prices"], "profile costs")
    c = Fraction(sum(costs), 64*M)
    check(c == Fraction(41265, 4096) > 10, "mean")
    print("Sum and mean lower bound", sum(costs), c)


def passages():
    # An affine upper bound on each half of [0,1] integrates by its midpoint.
    kinds = Counter()
    for bits in product((0, 1), repeat=4):
        changed = [i for i, (x, y) in enumerate(pairs(bits)) if x != y]
        ordered = {i: tuple(sorted((i, (i+1) % 4), key=bits.__getitem__)) for i in changed}
        total = 0
        for t in (Fraction(1, 4), Fraction(3, 4)):
            if len(changed) == 4:
                matching = [((i-1) % 4, i) for i in range(4) if bits[i] == int(t > Fraction(1, 2))]
            elif changed:
                matching = [tuple(changed)]
            else:
                matching = []
            check(sorted(i for pair in matching for i in pair) == changed, "local pairing")
            for i, j in matching:
                def gap(a, b):
                    return min(abs(a-b), 4-abs(a-b))
                lengths = [gap(a, b) for a, b in zip(ordered[i], ordered[j])]
                total += ((1-t)*lengths[0] + t*lengths[1])/2
        kind = len(changed)
        if kind == 2 and (changed[1] - changed[0]) % 2:
            kind = 1
        kinds[kind] += 1
        check(total == max(bits)-min(bits), "integral of local cost bounds")
    check(kinds == {0: 2, 1: 8, 2: 4, 4: 2}, "four-corner cases")
    q = [2, 5, 4, 9]
    def dist(x, y):
        return max(abs(a-b) for a, b in zip(vector(4, x), vector(4, y)))
    check([bit(x, 0) for x in q] == [0, 1, 0, 1], "alternating bit")
    check(all(dist(x, y) == 1 for x, y in pairs(q)), "unit sides")
    check(dist(2, 4) == dist(5, 9) == 2, "length-two diagonals")
    print("Local patterns, by type", [kinds[k] for k in (0, 1, 2, 4)], "and strict gain example")



def upper_witness(W):
    selected = [0, 2, 3, 6, 8, 9, 10, 12, 14, 16, 18,
                23, 24, 39, 40, 41, 42, 43, 46, 47, 50, 51]
    v = [12, 28, 60, 124, 252, 236, 204, 140]
    P = [W[i] for i in selected]
    check(sides(P + [v]) == sides([boundary(8)]), "patch boundary")
    order = [4, 5, 6, 7]
    additional = []
    for k in (2, 1, 0, 2, 1, 2):
        a = 12 + sum(1 << t for t in order[:k])
        u, w = 1 << order[k], 1 << order[k+1]
        additional.append([a, a+u, a+u+w, a+w])
        order[k], order[k+1] = order[k+1], order[k]
    check(order == [7, 6, 5, 4] and sides(additional) == sides([v]), "four-position witness")
    check(all((x ^ y).bit_count() == 1 for q in P + additional for x, y in pairs(q)),
          "ordinary squares")
    check(additional[2] == [12, 28, 156, 140] and W[13] == [12, 28, 154, 140],
          "common triangular half")
    print("Upper witness, ordinary squares", len(P), len(additional))
    frame = W[0]
    check(frame == [0, 1, 3, 2] and 0 in selected, "replacement face")
    top = [x+16 for x in frame]
    side = [[a, b, b+16, a+16] for a, b in pairs(frame)]
    check(sides(side + [top]) == sides([frame]), "replacement boundary")
    check(set(top).isdisjoint(x for q in W for x in q), "new cube vertices")
    check(all(x & 12 == 12 for q in additional for x in q), "disjoint components")
    check(all(frozenset(q) not in {frozenset(w) for w in W} for q in additional),
          "outside squares of the original filling")
    faces = [side[0], side[2], side[3], side[1], top]
    check(all(any(0 < height(x, 0) < 7 for x in q) for q in faces), "active faces")
    def cost(first):
        best = len(faces)
        for choices in product((0, 1), repeat=4):
            label = {x: bit(x, 0) for x in frame}
            label.update(dict(zip(top, choices)))
            best = min(best, sum(len({label[x] for x in q}) - 1 for q in faces[first:]))
        return best
    def distance(start, first):
        d = {x: int(x not in start)*100 for x in frame+top}
        for _ in range(len(d)):
            for i, q in enumerate(faces):
                for x, y in pairs(q):
                    d[x] = min(d[x], d[y]+int(i >= first))
                    d[y] = min(d[y], d[x]+int(i >= first))
        return min(d[x] for x in faces[first])
    for i in (0, 1):
        check(distance([0, 1], i)+distance([2, 3], i) == 1, "deletion distances")
    check((cost(0), cost(2)) == (3, 1), "minimum cuts before and after deletion")
    print("Replacement example, cut costs before and after deletion", cost(0), cost(2))



if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    W = data["two"]
    certify(data)
    hull_contacts(W)
    check(Counter(((x ^ y) | (x ^ z) | (x ^ w)).bit_count() for x, y, z, w in W)
          == {2: 45, 3: 2, 4: 5, 6: 2}, "varying bits")
    for r in (1, 2, 3, 4, 7):
        subdivision(W, r)
    A, seq, G = geometry(W, data)
    price(A, seq, G, data)
    passages()
    upper_witness(W)
    print("All finite certificates passed.")
