"""Integer verification for One turn and two turns in the discrete filling problem.

Run python3 anc/check.py from the source directory. Uses the standard library.
"""
from collections import defaultdict, deque
from itertools import combinations
import json
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(path):
    return zip(path, path[1:] + path[:1])


def heights(n, w):
    h = [bin(w).count("1")]
    for j in range(n):
        h.append(h[-1] + 1 - 2 * ((w >> j) & 1))
    return h[:-1]


def graph(n):
    size = 1 << n
    h = [heights(n, w) for w in range(size)]
    adj = [set() for _ in range(size)]
    for u, v in combinations(range(size), 2):
        if max(abs(a - b) for a, b in zip(h[u], h[v])) == 1:
            adj[u].add(v)
            adj[v].add(u)
    boundary = [(1 << j) - 1 for j in range(n)] + [size - (1 << j) for j in range(n)]
    for i, u in enumerate(boundary):
        for j in range(n):
            check(h[u][j] == min(abs(i - j), 2 * n - abs(i - j)), "boundary height")
    return adj, boundary


def weights(n, adj, seeds):
    def rotate(w):
        return ((2 * w) % (1 << n)) + 1 - (w >> (n - 1))

    def reverse(w):
        return sum(((w >> j) & 1) << (n - 1 - j) for j in range(n))

    cochain = {}

    def put(a, b, v):
        check(b in adj[a], "seed on non-edge")
        for e, t in [((a, b), v), ((b, a), -v)]:
            check(cochain.setdefault(e, t) == t, "conflicting weights")

    for a, b, value in seeds:
        for _ in range(2 * n):
            put(a, b, value)
            put(reverse(a), reverse(b), -value)
            a, b = rotate(a), rotate(b)
    return cochain


def dual(n, scale, seeds):
    adj, boundary = graph(n)
    cochain = weights(n, adj, seeds)

    def period(path):
        return sum(cochain.get(e, 0) for e in pairs(path))

    even = [i for i in range(1 << n) if bin(i).count("1") % 2 == 0]
    edges = sum(len(adj[a]) for a in even)
    count = tight = peak = 0
    for a, c in combinations(even, 2):
        for b, d in combinations(sorted(adj[a] & adj[c]), 2):
            val = abs(period([a, b, c, d]))
            peak = max(peak, val)
            count += 1
            tight += (val == scale)
    expected = [(4, 1, 1), (13, 12, 6), (40, 108, 64), (121, 850, 160),
                (364, 6208, 1000), (1093, 43330, 3164)]
    check((edges, count, tight) == expected[n - 2], "enumeration totals")
    action = period(boundary)
    check(peak > 0 and peak == scale, "square constraint")
    check(2 * action == scale * (41 if n == 7 else n * (n - 1)), "boundary period")
    print(n, edges, count, tight, peak, action)
    return adj, boundary


def distances(adj, root):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def disk(faces, adj, boundary):
    check(len(faces) == 41, "face count")
    parent = list(range(4 * len(faces)))
    sides = defaultdict(list)
    for i, face in enumerate(faces):
        check(len(face) == len(set(face)) == 4, "non-simple face")
        for j, (u, v) in enumerate(pairs(face)):
            check(v in adj[u], "non-edge")
            sides[u, v].append((4 * i + j, 4 * i + (j + 1) % 4))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    rim = []
    for u, v in pairs(boundary):
        check(len(sides[u, v]) == 2 and (v, u) not in sides, "boundary coefficient")
        rim.extend(sides.pop((u, v)))
    face_graph = [set() for _ in faces]
    for (u, v), copies in sides.items():
        check(len(copies) == 1 and (v, u) in sides, "non-unique pairing")
        if u < v:
            a, b = copies[0]
            y, x = sides[v, u][0]
            parent[root(a)] = root(x)
            parent[root(b)] = root(y)
            face_graph[a // 4].add(x // 4)
            face_graph[x // 4].add(a // 4)
    check(len(distances(face_graph, 0)) == len(faces), "disconnected faces")
    # Corners are identified only along paired sides, so links are connected.
    vertices = set(map(root, range(len(parent))))
    edge_count = len(rim) + len(sides) // 2
    check((len(vertices), edge_count) == (56, 96), "cell counts")
    check(len(vertices) - edge_count + len(faces) == 1, "Euler characteristic")
    successor = {root(a): root(b) for a, b in rim}
    check(len(successor) == len(rim) and set(successor) == set(successor.values()), "links")

    def label(v):
        return faces[v // 4][v % 4]

    start = next(v for v in successor if label(v) == 0)
    v, path = start, []
    while v in successor:
        path.append(v)
        v = successor.pop(v)
    check(v == start and not successor, "boundary components")
    check(list(map(label, path)) == boundary * 2, "winding")

    graph_disk = {v: set() for v in vertices}
    cells = []
    for i in range(len(faces)):
        cell = [root(4 * i + j) for j in range(4)]
        cells.append(cell)
        for a, b in pairs(cell):
            graph_disk[a].add(b)
            graph_disk[b].add(a)
    for i, u in enumerate(path):
        dist = distances(graph_disk, u)
        for j, v in enumerate(path):
            k = (i - j) % 14
            check(dist[v] >= min(k, 14 - k), "shortcut")
    print("Disk: 56 vertices, 96 edges, 41 faces, one boundary of length 28; all distances passed.")
    return cells, graph_disk, path


def shell_check(data, boundary):
    """Verify the circuit, two directed cochains and two cubical fillings."""
    def cubical(face):
        return all(bin(u ^ v).count("1") == 1 for u, v in pairs(face))

    def chain(terms):
        result = defaultdict(int)
        for coefficient, path in terms:
            for u, v in pairs(path):
                result[min(u, v), max(u, v)] += coefficient if u < v else -coefficient
        return {e: c for e, c in result.items() if c}

    def flux(path):
        total = 0
        for a, b in pairs(path):
            for i, j in combinations(range(7), 2):
                total += ((a >> i) & 1) * (((b >> j) & 1) - ((a >> j) & 1))
        return total

    shell = data["shell"]
    h = shell["loop"]
    marked = [f for f in data["disk"] if not cubical(f)]
    check(cubical(h) and len(marked) == 8, "marked patch")
    check(chain([(1, f) for f in marked]) == chain([(1, h)]), "patch boundary")
    check(flux(h) == 9 and flux(boundary) == 21, "signed square count")
    check(all(flux(f) == 1 for f in data["disk"] if cubical(f)), "disk complement")

    def winding(path):
        def point(w):
            bits = [(w >> i) & 1 for i in (0, 1, 2, 5)]
            return sum(bits), sum(j * x for j, x in enumerate(bits))

        return sum(u - x for (x, y), (u, v) in pairs(list(map(point, path)))
                   if min(x, u) == 1 and x != u and y + v <= 4)

    check(winding(boundary) == 1 and winding(h) == 2, "winding")
    squares = []
    for i, j in combinations(range(7), 2):
        a, b = 1 << i, 1 << j
        for v in range(128):
            if v & (a | b) == 0:
                squares.append([v, v + a, v + a + b, v + b])
    check(len(squares) == 672, "cubical face count")
    for index, target in enumerate([(11, 11), (9, 13)]):
        weight = {}
        for u, v in shell["weights"][index]:
            check(0 <= u < 128 and 0 <= v < 128 and cubical([u, v]), "cube edge")
            check((u, v) not in weight, "duplicate edge")
            weight[u, v], weight[v, u] = 1, -1

        def value(path):
            return sum(weight.get(e, 0) for e in pairs(path))

        check((value(boundary), -value(h)) == target, "shell period")
        check(max(abs(value(q)) for q in squares) == 1, "shell comass")
        filling = shell["upper"][index]
        check(len(filling) == [22, 13][index], "shell cost")
        for f in filling:
            check(len(f) == len(set(f)) == 4 and cubical(f) and min(f) >= 0 and max(f) < 128,
                  "invalid cube square")
        check(chain([(1, f) for f in filling]) == chain([(1 - index, boundary), (-1, h)]),
              "shell boundary")
    print("Patch, winding, 672 cube squares, two cochains and both completions passed.")


def main():
    def reject(token):
        raise ValueError("expected an integer, got " + token)

    data = json.loads(Path(__file__).with_name("certificate.json").read_text(),
                      parse_float=reject, parse_constant=reject)
    print("n edges squares tight peak boundary")
    for n in range(2, 8):
        adj, boundary = dual(n, data["scale"][str(n)], data["seeds"][str(n)])
    disk(data["disk"], adj, boundary)
    shell_check(data, boundary)


if __name__ == "__main__":
    main()
