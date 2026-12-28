"""Integer and rational checks for the primal and dual edge difference paper."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def check(predicate, message):
    if not predicate:
        raise ValueError(message)


def word_height(x, n):
    a = bin(x).count("1")
    out = [a]
    for i in range(n):
        a += 1 - 2 * ((x >> i) & 1)
        out.append(a)
    return out


def graph(n):
    H = [word_height(x, n) for x in range(1 << n)]
    edges = []
    for x, y in combinations(range(1 << n), 2):
        a = [((y >> i) & 1) - ((x >> i) & 1) for i in range(n)]
        a = [i for i in a if i]
        alt = len(a) % 2 == 1 and all(i == -j for i, j in zip(a, a[1:]))
        check(alt == (max(abs(i - j) for i, j in zip(H[x], H[y])) == 1), "word metric")
        if alt:
            edges.append((x, y))
    return edges


def target(n):
    b = [(1 << k) - 1 for k in range(n)] + [(1 << n) - (1 << k) for k in range(n)]
    S = Counter()
    for x, y in zip(b, b[1:] + b[:1]):
        S[x, x] += 1
        S[y, x] -= 1
    return S


def images(n, x, y):
    def rho(x):
        return (2 * x) % (1 << n) + 1 - (x >> (n - 1))

    def inverse(x):
        return (x >> 1) | ((1 - x % 2) << (n - 1))

    def sigma(x):
        return int(format(x, "0%db" % n)[::-1], 2)

    for u, v, a in ((x, y, 1), (sigma(x), inverse(sigma(y)), -1)):
        for _ in range(4 * n):
            yield u, v, a
            u, v, a = rho(v), u, -a


def atom(x, y, u, v, t):
    return ((x, u, t), (y, v, t), (x, v, -t), (y, u, -t))


def compare(C, S, d):
    check(all(C[k] == d * S[k] for k in set(C) | set(S)), "wrong signed sum")


def dual(n, data, S, E):
    W = {}
    for i, j, t in data["dual"]:
        for x, y, sign in images(n, i, j):
            check(W.setdefault((x, y), sign * t) == sign * t, "inconsistent orbit")
    W = Counter(W)
    norm = max(abs(W[x, u] - W[x, v] - W[y, u] + W[y, v]) for x, y in E for u, v in E)
    value = sum(W[k] * S[k] for k in S)
    check(norm == data["dual_unit"], "wrong dual unit")
    check(
        (len(E), norm, value)
        == {3: (13, 20, 156), 4: (40, 36, 496), 5: (121, 72, 1520)}[n],
        "wrong dual data",
    )
    return Fraction(value, norm)


def upper(n, rows, S, E, orbit):
    C = Counter()
    cost = 0
    for x, y, u, v, t in rows:
        check(tuple(sorted((x, y))) in E and tuple(sorted((u, v))) in E, "nonedge")
        cost += abs(t)
        for a, b, c in atom(x, y, u, v, t):
            if orbit:
                for i, j, sign in images(n, a, b):
                    C[i, j] += c * sign
            else:
                C[a, b] += c
    return C, cost


def parity_bound(q, n, d):
    k = -((-q.numerator * d) // q.denominator)
    return k + ((n * d - k) % 2)


def signed_counts(n, E, rows):
    """Independently compute the signed pairing and the merged-list formula."""

    def value(a, b, c, d):
        X = [i for i in range(n) if (a ^ b) >> i & 1]
        Y = [j for j in range(n) if (c ^ d) >> j & 1]
        K = sum(
            (1 if i <= j else -1)
            * (((a >> i) & 1) - ((b >> i) & 1))
            * (((c >> j) & 1) - ((d >> j) & 1))
            for i in X
            for j in Y
        )
        bits = sorted([(i, 0) for i in X] + [(j, 1) for j in Y])
        s = 1 if (a >> X[0]) & 1 else -1
        t = 1 if (c >> Y[0]) & 1 else -1
        t0 = s * t * sum((-1) ** k for k, (_, side) in enumerate(bits) if not side)
        check(K == t0 and K % 2 == 1, "alternation")
        if abs(K) > 1:
            check(
                sum(x[1] != y[1] for x, y in zip(bits, bits[1:] + bits[:1])) >= 6,
                "interlacing",
            )
        return K

    for a, b in E:
        for c, d in E:
            value(a, b, c, d)
    counts = Counter(value(a, b, c, d) * t for a, b, c, d, t in rows)
    check(counts == {1: {3: 15, 4: 26, 5: 41}[n], 3: n - 2}, "signed multiplicities")
    print(f"n={n}  two-turn terms of weight 1 and 3: {counts[1]} and {counts[3]}")


def verify(n, data):
    S, E = target(n), graph(n)
    signed_counts(n, E, data["double"])
    q = dual(n, data, S, E)
    C, cost = upper(n, data["orbit"], S, E, True)
    a = data["turns"]
    compare(C, S, 8 * n * a)
    check(Fraction(cost, a) == q, "real gap between upper and lower bounds")
    C, two = upper(n, data["double"], S, E, False)
    compare(C, S, 2)
    one = parity_bound(q, n, 1)
    check(parity_bound(q, n, 2) == two, "integer gap at two turns")
    check(2 * one >= 2 * n * n - n, "finite one-turn threshold")
    check((one, two) == {3: (9, 16), 4: (14, 28), 5: (23, 44)}[n], "finite costs")
    print(f"n={n}  real={q}  integer one turn >= {one}  integer two turns = {two}")


def check_medians():
    for r in range(1, 101):
        for l in (r, r + 1):
            check(sum(abs(i - r // 2) for i in range(l)) == l * l // 4, "median cost")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    for n in (3, 4, 5):
        verify(n, data[str(n)])
    check_medians()
    check(Fraction(44, 50) + Fraction(1, 10) == Fraction(49, 50), "two turns")
    check(Fraction(190, 225) + Fraction(1, 10) == Fraction(17, 18), "real")
    print("All finite certificates passed.")
