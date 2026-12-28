"""Check the certificates for square fillings and incident edge differences.

Python 3, standard library only. No optimization solver is used.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json


def check(ok, what):
    if not ok:
        raise ValueError(what)


def pairs(path):
    return zip(path, path[1:] + path[:1])


def color(x):
    return bin(x).count("1") % 2


def cycle(n):
    return [(1 << i) - 1 for i in range(n)] + [(1 << n) - (1 << i) for i in range(n)]


def adjacent(x, y):
    changes = [
        int(i) - int(j)
        for i, j in zip(*[bin(z)[2:].zfill(max(x, y).bit_length()) for z in (x, y)])
        if i != j
    ]
    return len(changes) % 2 and all(i == -j for i, j in zip(changes, changes[1:]))


def graph(n):
    neighbors = [set() for _ in range(1 << n)]
    edges = []
    for a, b in combinations(range(1 << n), 2):
        if adjacent(a, b):
            neighbors[a].add(b)
            neighbors[b].add(a)
            edges.append((b, a) if color(a) else (a, b))
    return edges, neighbors


def rho(n, x):
    return (x << 1) % (1 << n) + 1 - (x >> (n - 1))


def sigma(n, x):
    return int(bin(x)[2:].zfill(n)[::-1], 2)


def put(W, a, b, value):
    check(W.setdefault((a, b), value) == value, "inconsistent orbit")


def atom(C, x, y, u, v, t):
    C[x, u] += t
    C[x, v] -= t
    C[y, u] -= t
    C[y, v] += t


def target(n, d, marks):
    C = Counter()
    for j, (a, b) in enumerate(pairs(cycle(n))):
        C[a, a] += d
        C[b, a] -= d
        atom(C, a, b, a, b, -marks[j])
    return C


def equal(A, B):
    return all(A[key] == B[key] for key in set(A) | set(B))


def dual(n, data):
    W = {}
    for a, b, k in data["seeds"]:
        for _ in range(2 * n):
            put(W, a, b, k)
            put(W, sigma(n, b), sigma(n, a), k)
            a, b = rho(n, a), rho(n, b)
    W = Counter(W)
    E, adj = graph(n)
    ordinary = []
    disjoint = []
    for (x, y), (u, v) in product(E, repeat=2):
        if v in adj[x] and y in adj[u]:
            value = W[x, u] + W[y, v] - W[x, v] - W[y, u]
            (ordinary if x == u or y == v else disjoint).append(value)
    value = sum(W[x, x] - W[y, x] for x, y in pairs(cycle(n)))
    r = data["unit"]
    row = (
        len(E),
        len(ordinary) + len(disjoint),
        r,
        max(ordinary + disjoint),
        -min(ordinary),
        -min(disjoint),
        value,
    )
    print("Matrix lower bound", n, row)
    check(
        row
        == {
            3: (13, 121, 2, 2, 2, 4, 18),
            4: (40, 808, 2, 2, 2, 4, 32),
            5: (121, 5221, 12, 12, 12, 28, 300),
        }[n],
        "dual table",
    )


def square_test(n, data):
    W = {}
    for a, b, k in data:
        for _ in range(2 * n):
            for i, j, s in [(a, b, 1), (sigma(n, a), sigma(n, b), -1)]:
                check(adjacent(i, j), "bad edge seed")
                put(W, i, j, s * k)
                put(W, j, i, -s * k)
            a, b = rho(n, a), rho(n, b)
    W = Counter(W)
    E, adj = graph(n)
    count = peak = 0
    for a, c in combinations([i for i in range(1 << n) if not color(i)], 2):
        for b, d in combinations(adj[a] & adj[c], 2):
            count += 1
            peak = max(peak, abs(W[a, b] + W[b, c] + W[c, d] + W[d, a]))
    row = len(E), count, peak, sum(W[k] for k in pairs(cycle(n)))
    print("Square lower bound", n, row)
    check(
        row == {6: (364, 6208, 8, 120), 7: (1093, 43330, 56, 1148)}[n],
        "square lower bound",
    )


def normalize(x, y, u, v, t):
    if color(x):
        x, y, t = y, x, -t
    if color(u):
        u, v, t = v, u, -t
    return x, y, u, v, t


def analyze(n, d, rows, marks, expected):
    C = Counter()
    L = H = 0
    ports = defaultdict(lambda: ([], []))
    for x, y, u, v, t in rows:
        check((x, y, u, v, t) == normalize(x, y, u, v, t), "orientation")
        check(all(0 <= z < 1 << n for z in (x, y, u, v)), "word range")
        check(all(adjacent(i, j) for i, j in product((x, u), (y, v))), "nonedge")
        atom(C, x, y, u, v, t)
        L += abs(t)
        if x != u and y != v and t < 0:
            H -= t
        # Use the first edge as the common diagonal for the splitting identity.
        if x != u:
            ports[x, u][int(t < 0)].extend([y] * abs(t))
        if y != v:
            ports[y, v][int(t < 0)].extend([x] * abs(t))
    check(equal(C, target(n, d, marks)), "wrong target")
    check((L, H) == expected, "wrong length or disjoint count")
    Q = []
    for (a, b), (positive, negative) in ports.items():
        check(len(positive) == len(negative), "unbalanced ordered pair")
        for c, e in zip(positive, negative):
            if c != e:
                Q.append([b, c, a, e])
    check_chain(n, d, Q)
    check(len(Q) <= (L - d * n + sum(marks)) // 2 + H, "reconstruction")
    print(
        "Representation",
        n,
        d,
        "length",
        L,
        "negative disjoint",
        H,
        "reconstructed squares",
        len(Q),
    )


def check_chain(n, d, Q):
    C = Counter()
    for q in Q:
        check(len(q) == len(set(q)) == 4, "degenerate square")
        for x, y in pairs(q):
            check(0 <= x < 1 << n and adjacent(x, y), "wrong square")
            C[x, y] += 1
            C[y, x] -= 1
    for x, y in pairs(cycle(n)):
        C[x, y] -= d
        C[y, x] += d
    check(not any(C.values()), "wrong square chain")


def from_squares(n, d, Q):
    # Pair the internal edges and orient each path or circuit of opposite sides.
    sides = {}
    M = defaultdict(list)
    for i, q in enumerate(Q):
        for j, edge in enumerate(pairs(q)):
            sides[i, j] = edge
            M[edge].append((i, j))
    other = {}
    for (x, y), group in M.items():
        for a, b in zip(group, M.get((y, x), [])):
            other[a] = b
    mark = {}
    for a in sides:
        if a in mark:
            continue
        mark[a] = 0
        stack = [a]
        while stack:
            u = stack.pop()
            i, j = u
            nb = [(i, (j + 2) % 4)]
            if u in other:
                nb.append(other[u])
            for v in nb:
                if v not in mark:
                    mark[v] = 1 - mark[u]
                    stack.append(v)
                check(mark[v] + mark[u] == 1, "orientation conflict")
    rows = []
    for i, q in enumerate(Q):
        j = next(k for k in range(4) if mark[i, k] == mark[i, (k + 1) % 4] == 0)
        x, y, u, v = q[j:] + q[:j]
        rows += [normalize(u, y, x, y, 1), normalize(u, v, x, v, -1)]
    for pos, (x, y) in sides.items():
        if pos not in other and mark[pos]:
            rows.append(normalize(x, y, x, y, 1))
    analyze(n, d, rows, [0] * (2 * n), (2 * len(Q) + d * n, 0))

    # For d=2, link the copies of each boundary step before alternating marks.
    if d == 2:
        for x, y in pairs(cycle(n)):
            a, b = [u for u in M[x, y] if u not in other]
            other[a] = b
            other[b] = a
        mark.clear()
        for a in sides:
            if a in mark:
                continue
            u = a
            while u not in mark:
                i, j = u
                v = (i, (j + 2) % 4)
                mark[u], mark[v] = 0, 1
                u = other[v]
            check(u == a, "circuit of opposite sides")
        check(all(mark[u] != mark[other[u]] for u in sides), "boundary pairing")
        rows = []
        for i, q in enumerate(Q):
            j = next(k for k in range(4) if mark[i, k] == mark[i, (k + 1) % 4] == 0)
            x, y, u, v = q[j:] + q[:j]
            rows += [normalize(u, y, x, y, 1), normalize(u, v, x, v, -1)]
        skew_check(n, rows, False)
        rows = []
        for i, j in combinations(range(n), 2):
            x = (1 << j) - (1 << (i + 1))
            y = x + (1 << i)
            u = y + (1 << j)
            v = x + (1 << j)
            for a, b, c, e, w in [(u, y, x, y, 1), (u, v, x, v, -1)]:
                rows += [normalize(a, b, c, e, w), normalize(c, e, a, b, -w)]
        skew_check(n, rows, True)


def skew_check(n, rows, require_skew):
    U = Counter()
    C = Counter()
    for x, y, u, v, t in rows:
        check(adjacent(x, y) and adjacent(u, v) and (x == u or y == v), "incidence")
        check(not color(x) and not color(u), "skew orientations")
        U[(x, y), (u, v)] += t
        atom(C, x, y, u, v, t)
    check(equal(C, target(n, 2, [1] * (2 * n))), "skew target")
    norm = sum(map(abs, U.values()))
    check(norm == (84 if require_skew else 82), "matrix norm")
    check(all(U[e, f] == -U[f, e] for e, f in U) == require_skew, "skew status")
    T = Counter()
    for (x, y), (u, v) in {tuple(sorted(key)) for key in U}:
        t = U[(x, y), (u, v)] - U[(u, v), (x, y)]
        T[(x, u, y) if y == v else (y, v, x)] += t
    check(sum(map(abs, T.values())) == norm, "triangle mass")
    odd = [q for q, t in T.items() if t % 2]
    check(bool(odd) != require_skew, "triangle parity")
    occurrences = defaultdict(list)
    for i, q in enumerate(odd):
        for a, b in pairs(q):
            occurrences[tuple(sorted((a, b)))].append((i, 1 if a < b else -1))
    check(all(len(v) % 2 == 0 for v in occurrences.values()), "cycle mod two")
    # Test one pairing of the odd triangles for orientability.
    neighbors = defaultdict(list)
    for v in occurrences.values():
        for (i, a), (j, b) in zip(v[::2], v[1::2]):
            neighbors[i].append((j, -a * b))
            neighbors[j].append((i, -a * b))
    signs = {}
    conflict = False
    for j in range(len(odd)):
        if j in signs:
            continue
        signs[j] = 1
        todo = [j]
        while todo:
            i = todo.pop()
            for k, t in neighbors[i]:
                s = t * signs[i]
                if k not in signs:
                    signs[k] = s
                    todo.append(k)
                elif signs[k] != s:
                    conflict = True
    check(conflict != require_skew, "orientation test")
    print(
        "Skew target, norm",
        norm,
        "skew coefficients",
        require_skew,
        "odd triangles",
        len(odd),
        "orientation conflict",
        conflict,
    )


def packing_check(a, patch, k):
    # Test the tiling identity with the actual three-turn patch.
    # Lines have slopes 5 down to 0 and consecutive intercepts.
    n = 6 * k
    order = list(range(n))
    groups = defaultdict(set)
    from fractions import Fraction

    for i, j in combinations(order, 2):
        u, v = 5 - i // k, 5 - j // k
        if u == v:
            continue
        t = Fraction((j % k) - (i % k), u - v)
        groups[t, u * t + i % k].update([i, j])
    total = Counter()
    count = saved = 0
    A = [a[i // k] for i in order]

    def edge(x, i, sign):
        y = x + (1 << i)
        total[x, x] += sign * 3
        total[y, x] -= sign * 3
        atom(total, x, y, x, y, -sign * A[i])
        return y

    def reverse_block(block, selected):
        nonlocal count, saved
        j = order.index(block[0])
        check(order[j : j + len(block)] == block, "sweep order")
        x = sum(1 << t for t in order[:j])
        if selected:

            def embed(w):
                return x + sum(1 << t for z, t in enumerate(block) if (w >> z) & 1)

            check([A[t] for t in block] == a, "wire labels")
            for p, q, r, s, v in patch:
                atom(total, embed(p), embed(q), embed(r), embed(s), v)
            saved += 1
        else:
            for sign, seq in [(1, block), (-1, block[::-1])]:
                start = x
                for t in seq:
                    start = edge(start, t, sign)
        count += len(block) * (len(block) - 1) // 2
        order[j : j + len(block)] = block[::-1]

    for (t, y), block in sorted(groups.items()):
        pick = t.denominator == 1 and 0 <= y < k and 0 <= y - 5 * t < k
        reverse_block(sorted(block), pick)
    for j in reversed(range(6)):
        reverse_block(list(range(j * k, (j + 1) * k)), False)
    check(order == list(reversed(range(n))), "incomplete sorting")
    check(2 * count == n * (n - 1) and 5 * saved >= k * k, "packing count")
    check(equal(total, target(n, 3, A + [3 - i for i in A])), "packed target")
    print("Packing test", n, "coordinates,", saved, "selected blocks")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    for size in (3, 4, 5):
        dual(size, data["dual"][str(size)])
    for size in (6, 7):
        square_test(size, data["cochains"][str(size)])
    for size, expected in [(3, (16, 2)), (4, (28, 4)), (5, (46, 3)), (6, (70, 1))]:
        analyze(size, 2, data["witness"][str(size)], [0] * (2 * size), expected)
    Q = data["two_turn_squares"]
    check(len(Q) == 41, "wrong two-turn cost")
    check_chain(7, 2, Q)
    from_squares(7, 2, Q)
    a, patch = data["marked"]
    check(a == [0, 0, 1, 3, 0, 0], "mark list")
    analyze(6, 3, patch, a + [3 - i for i in a], (86, 2))
    for k in (1, 3, 10, 13):
        packing_check(a, patch, k)
    print("All finite certificates passed.")
