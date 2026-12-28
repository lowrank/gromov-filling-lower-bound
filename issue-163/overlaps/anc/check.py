"""Exact calculations for overlapping patches and ordinary cube completions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json


def check(test, what):
    if not test:
        raise ValueError(what)


def sides(loop):
    return zip(loop, loop[1:] + loop[:1])


def rots(h):
    # Fourteen shifts and their reflected circuits.
    for _ in range(14):
        yield h
        yield [int(format(x, "07b")[::-1], 2) for x in reversed(h)]
        h = [2 * x % 128 + 1 - (x >> 6) for x in h]


def indices(h):
    result = []
    for a, b in sides(h):
        m = a ^ b
        check(m > 0 and m & (m - 1) == 0, "non-cube edge")
        result.append((m.bit_length() - 1, 1 if a < b else -1))
    return result


ARROWS = {"X": (1, 0), "Y": (0, 1), "D": (1, 1), "x": (-1, 0),
          "y": (0, -1), "d": (-1, -1), ".": (0, 0)}


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def arrows(word):
    v = [ARROWS[k] for k in word]
    check(all(det(a, b) >= 0 for a, b in combinations(v, 2)), "direction order")
    return v


def walls(v, k, path):
    """Each nonzero segment is (x0,y0,x1,y1) at offsets 0 and 1."""
    def letter(i):
        return v[i] if 0 <= i < len(v) else (0, 0)

    p = (0, 0, 0, 0)
    out = []
    for i, sign in path:
        steps = [letter(k + i) + (0, 0), (0, 0) + letter(k + i + 1)]
        if sign < 0:
            steps.reverse()
        for step in steps:
            if any(step):
                q = tuple(x + sign * d for x, d in zip(p, step))
                out.append((p, q))
                p = q
    check(not any(p), "path did not close")
    return out


def critical(lines):
    X, Y, D = set(), set(), set()
    for p, q in lines:
        x, y, a, b = p
        if x == q[0] and a == q[2]:
            X.add((x, a))
        elif y == q[1] and b == q[3]:
            Y.add((y, b))
        else:
            check(y - x == q[1] - q[0] and b - a == q[3] - q[2], "slope")
            D.add((y - x, b - a))
    cuts = {F(0), F(1)}

    def root(u, v):
        if u * v < 0:
            cuts.add(F(u, u - v))

    for group in (X, Y, D):
        for (a, b), (c, d) in combinations(group, 2):
            root(a - c, b - d)
    for (x, a), (y, b), (d, c) in product(X, Y, D):
        root(x + d - y, a + c - b)
    return sorted(cuts)


def excess(lines, t):
    # Scale by t.denominator. Each vertical unit strip has a fixed
    # crossing order, and its cross section is affine in the abscissa.
    a, b = t.numerator, t.denominator

    def point(p):
        x, y, u, v = p
        return x * (b - a) + u * a, y * (b - a) + v * a

    columns = {}
    for p, q in lines:
        x, y = point(p)
        u, v = point(q)
        if x == u:
            continue
        sign = 1 if x < u else -1
        if sign == -1:
            x, u, y, v = u, x, v, y
        slope = int(y != v)
        check(v - y == slope * (u - x), "nonvertical edge")
        for j in range(x, u):
            height = 2 * y + slope * (2 * (j - x) + 1)
            columns.setdefault(j, []).append((height, sign))

    total = 0
    for row in columns.values():
        last = winding = 0
        for height, sign in sorted(row):
            total += (height - last) * (winding - int(winding > 0))
            winding += sign
            last = height
        check(winding == 0, "unbalanced column")
    return F(total, 2 * b * b)


def integral(v, path):
    result = F(0)
    for k in range(-7, len(v)):
        lines = walls(v, k, path)
        cuts = critical(lines)
        check(all(6 % t.denominator == 0 for t in cuts), "offset partition")
        left = excess(lines, F(0))
        for a, b in zip(cuts, cuts[1:]):
            right = excess(lines, b)
            result += (b - a) * (left + 4 * excess(lines, (a + b) / 2) + right) / 6
            left = right
    return result


def tabulate(h, words):
    result = []
    for word in words:
        v = arrows(word)
        line = [integral(v, indices(p)) for p in rots(h)]
        result.append(line)
    return result


def area(path, i, j):
    return sum(((x >> i) & 1) * (((y >> j) & 1) - ((x >> j) & 1)) for x, y in sides(path))


def check_faces(data):
    h = data["h"]
    B = [(1 << j) - 1 for j in range(7)] + [128 - (1 << j) for j in range(7)]

    def balance(paths):
        count = Counter()
        for n, p in paths:
            for x, y in sides(p):
                count[min(x, y), max(x, y)] += n if x < y else -n
        return all(v == 0 for v in count.values())

    def ordinary(p):
        return all(bin(x ^ y).count("1") == 1 for x, y in sides(p))

    for name, number, d, t in [("patch", 8, 0, 1), ("double", 33, 2, -1),
                               ("single", 22, 1, -1), ("replace", 13, 0, 1)]:
        fs = data[name]
        check(len(fs) == number, "square count")
        check(balance([(1, q) for q in fs] + [(-d, B), (-t, h)]), "circuit")
        neg = 0
        for q in fs:
            check(len(set(q)) == len(q) == 4 and 0 <= min(q) <= max(q) < 128, "square")
            check(ordinary(q) == (name != "patch"), "type")
            for x, y in sides(q):
                flips = [((x >> j) & 1) for j in range(7) if (x ^ y) >> j & 1]
                check(len(flips) % 2 == 1 and all(a != b for a, b in zip(flips, flips[1:])),
                      "alternation")
            neg += sum(area(q, i, j) for i, j in combinations(range(7), 2)) == -1
        if name != "patch":
            check(neg == {"double": 0, "single": 5, "replace": 2}[name], "orientation")
    for p in rots(h):
        check(sum(area(p, i, j) for i, j in combinations(range(7), 2)) == 9, "flux")
        check(all(area(p, i, i + 1) >= 0 for i in range(6)), "neighbor flux")
    print("All four face lists and their signed boundaries passed.")
    return B


def projection(word, group):
    size = sum((word >> i) & 1 for i in group)
    return [[F(i == j) if (word >> j) & 1 else F((word >> i) & 1, size + 1)
             for j in group] for i in group]


def rank_matrix(p, I, J):
    rect = list(product(range(len(I)), range(len(J))))
    m = [[F(0) for _ in rect] for _ in rect]
    for u, v in sides(p):
        P = projection(u, I)
        Q, R = projection(u, J), projection(v, J)
        for s, (i, j) in enumerate(rect):
            for t, (a, b) in enumerate(rect):
                m[s][t] += P[i][a] * (R[j][b] - Q[j][b])
    return m


def determinant(m):
    d = F(1)
    for i in range(len(m)):
        j = next((j for j in range(i, len(m)) if m[j][i]), None)
        if j is None:
            return F(0)
        if i != j:
            d = -d
            m[i], m[j] = m[j], m[i]
        d *= m[i][i]
        for k in range(i + 1, len(m)):
            f = m[k][i] / m[i][i]
            m[k] = [x - f * y for x, y in zip(m[k], m[i])]
    return d


def ranks(B, h):
    seen = set()
    rectangles = [([0, 2, 3], [1, 5]), ([0, 3], [2, 6]), ([1, 2, 5], [4, 6])]
    full, half = [], []
    polys = [lambda t: (2*t-3)*(4*t-3)*(28*t*t-54*t+27)/648,
             lambda t: -(10*t*t-18*t+9)/16,
             lambda t: -(5*t-6)*(7*t-6)*(13*t*t-24*t+12)/864]
    for (I, J), poly in zip(rectangles, polys):
        pairs = {tuple(sorted(p)) for p in product(I, J)}
        check(not (pairs & seen) and not (set(I) & set(J)), "rectangles")
        seen |= pairs
        check(sum(1 - area(h, *t) for t in pairs) == 2, "rectangle area")
        P, Q = rank_matrix(B, I, J), rank_matrix(h, I, J)
        for k in range(len(P)+1):
            t = F(k)
            check(determinant([[a-t*b for a, b in zip(u, v)] for u, v in zip(P, Q)])
                  == poly(t), "polynomial interpolation")
        for t, values in [(F(1), full), (F(1, 2), half)]:
            values.append(determinant([[a - t * b for a, b in zip(u, v)] for u, v in zip(P, Q)]))
    check(full == [F(-1, 648), F(-1, 16), F(1, 864)], "determinants at one")
    check(half == [F(7, 324), F(-5, 32), F(-455, 13824)], "determinants at one half")
    print("Determinants at 1 and 1/2 passed for the three disjoint rectangles.")


def aligned(data):
    rows = []
    V = list(map(arrows, data["aligned"]))
    for i, j in combinations(range(7), 2):
        check(sum(det(v[i], v[j]) for v in V) <= 2, "aligned capacity")
    for v in V:
        row = [excess(walls(v, 0, indices(p)), F(0)) for p in rots(data["h"])]
        check(row[:14] == row[14:], "reflection")
        rows.append(row)
        print("aligned", *row[:14])
    check(all(sum(t) == 2 for t in zip(*rows)), "aligned gain")


def sliding(data):
    words = data["sliding"]
    weights = [2, 1, 2, 1]
    capacity = Counter()
    for w, word in zip(weights, words):
        v = arrows(word)
        for i, j in combinations(range(len(v)), 2):
            capacity[j - i] += w * det(v[i], v[j])
    check([capacity[i] for i in range(1, 11)] == [16, 28, 32, 32, 30, 28, 20, 16, 10, 4],
          "translate capacities")
    check(all(k <= 10 or not v for k, v in capacity.items()), "support")
    rows = tabulate(data["h"], words)
    for row in rows:
        print("sliding times 216", *(216 * x for x in row[:14]))
    values = [sum(x * w for x, w in zip(t, weights)) / 32 for t in zip(*rows)]
    check(values[:14] == [values[14 + (i ^ 1)] for i in range(14)], "phase pairing")
    check(min(values) == F(289, 576), "translate gain")
    print("Combined times 6912", *(6912 * x for x in values))
    check(2 * (min(values) - F(7, 8191)) / (1 + F(5, 8191)) - 1 >= F(1, 1000),
          "separated scales")
    print("All 28 phases passed. Equal-scale excess at least 1/288 per unit of squared scale.")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    boundary = check_faces(data)
    ranks(boundary, data["h"])
    aligned(data)
    sliding(data)
