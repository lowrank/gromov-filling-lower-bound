"""Check the circuit and construct all the signed fillings in Lemma 4.1, then verify the matrix and ordinary replacement."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def edges(loop):
    return zip(loop, loop[1:] + loop[:1])


def edge(a, b):
    return ((a, b), 1) if a < b else ((b, a), -1)


def boundary(loop):
    out = Counter()
    for a, b in edges(loop):
        key, sign = edge(a, b)
        out[key] += sign
    return out


def clean(chain):
    return Counter({x: v for x, v in chain.items() if v})


def mass(chain):
    return sum(map(abs, chain.values()))


N = 7
BITS = tuple(1 << i for i in range(N))
FULL = (1 << N) - 1
B = [i - 1 for i in BITS] + [FULL ^ (i - 1) for i in BITS]
data = json.loads(Path(__file__).with_name("certificate.json").read_text())
h = data["h"]
patch = data["patch"]
target = boundary(B)
target.subtract(boundary(h))
target = clean(target)


def check_patch():
    check(len(h) == 14 and len(set(h)) == 14 and len(patch) == 8, "sizes")
    out = Counter()
    for loop in patch:
        check(len(loop) == len(set(loop)) == 4, "four-cycle")
        for a, b in edges(loop):
            check(0 <= a <= FULL and 0 <= b <= FULL, "word range")
            signs = [bool(b & i) for i in BITS if (a ^ b) & i]
            check(
                len(signs) % 2 == 1 and all(x != y for x, y in zip(signs, signs[1:])),
                "alternation",
            )
        out.update(boundary(loop))
    check(clean(out) == boundary(h), "sum of eight boundaries")
    for cycle in (B, h):
        check(all((a ^ b) in BITS for a, b in edges(cycle)), "ordinary steps")
        for i in BITS:
            check(sum(a ^ b == i for a, b in edges(cycle)) == 2, "two changes")
    for i, j in combinations(BITS, 2):
        check(any(not (a & (i | j)) for a in h), "two-interval cover")
    rows = [
        sum(
            int(bool(a & i)) * (int(bool(b & j)) - int(bool(a & j)))
            for j in BITS
            if i < j
            for a, b in edges(h)
        )
        for i in BITS
    ]
    check(rows == [2, 2, 1, 2, 1, 1, 0] and sum(rows) == 9, "area")
    print("Eight square boundaries and alternating edges passed. Signed area 9.")


def face(x, i, j):
    check(i in BITS and j in BITS and i < j and not (x & (i | j)), "face")
    return (x, x | i, x | i | j, x | j)


def d2(chain):
    result = Counter()
    for f, multiplicity in chain.items():
        for e, v in boundary(face(*f)).items():
            result[e] += multiplicity * v
    return clean(result)


def top(x, P):
    return x & P == P


def cross(loop, P):
    return any(top(x, P) for x in loop) and not all(top(x, P) for x in loop)


def positive(P):
    """Construct the positive squares accounting for all crossings of the cut."""
    p = min(i for i in BITS if i & P)
    q = max(i for i in BITS if i & P)
    free = FULL ^ P
    hi = (q - 1) & free
    lo = free & ~(p - 1)
    incoming = [(x ^ y, x & free) for x, y in edges(h) if not top(x, P) and top(y, P)]
    outgoing = [(x ^ y, x & free) for x, y in edges(h) if top(x, P) and not top(y, P)]
    check(len(incoming) == len(outgoing) <= 1, "single visit")
    # If h misses the upper part, subtract and add the minimum entrance.
    r, X = incoming[0] if incoming else (p, lo)
    s, Y = outgoing[0] if outgoing else (p, lo)
    result = Counter()
    for k, x, y in ((q, hi, X), (p, Y, lo)):
        for i in BITS:
            if (x ^ y) & i:
                u = (P ^ k) | (x & ~i)
                result[u, min(k, i), max(k, i)] += 1
                x ^= i
        check(x == y, "free coordinate adjustment")
    for i, j, x in ((r, q, X), (p, s, Y)):
        if i != j:
            result[(P ^ i ^ j) | x, i, j] += 1
    check(mass(result) <= 14, "crossing cost")
    return result


def contract(chain, P):
    """Delete one coordinate per step on each side, retaining P inside."""
    initial = mass(chain)
    result = Counter()
    for i in BITS:
        projected = Counter()
        for (x, y), v in chain.items():
            check(top(x, P) == top(y, P), "uncanceled entrance")
            j = x ^ y
            check(j in BITS and x < y, "directed ordinary edge")
            if (top(x, P) and (P & i)) or not ((x | y) & i):
                projected[x, y] += v
            elif i != j:
                u = x & ~i
                f = (u, min(i, j), max(i, j))
                check(not cross(face(*f), P), "swept square crosses the cut")
                result[f] += v if i < j else -v
                projected[u, y & ~i] += v
        chain = clean(projected)
        check(mass(chain) <= initial, "contraction length")
    check(not chain and mass(result) <= N * initial, "contraction cost")
    return result


def verify(P):
    squares = positive(P)
    residual = target.copy()
    residual.subtract(d2(squares))
    residual = clean(residual)
    check(mass(residual) <= 84, "residual length")
    rest = contract(residual, P)
    check(d2(rest) == residual, "oriented residual")
    squares.update(rest)
    check(d2(squares) == target, "full signed boundary")
    check(
        all(v >= 0 or not cross(face(*f), P) for f, v in squares.items()),
        "negative square on cut",
    )
    neg = sum(-v for v in squares.values() if v < 0)
    check(neg <= 588 and sum(squares.values()) == 12, "negative budget")
    return neg


def eliminate(A, p):
    """Determinant of the left block and row reduction, modulo p."""
    R = [r[:] for r in A]
    d = 1
    n = len(R)
    for i in range(n):
        k = next((k for k in range(i, n) if R[k][i] % p), None)
        if k is None:
            return 0, None
        if i != k:
            R[i], R[k] = R[k], R[i]
            d = -d
        d = d * R[i][i] % p
        a = pow(R[i][i], p - 2, p)
        R[i] = [x * a % p for x in R[i]]
        for j in range(n):
            if i != j:
                a = R[j][i]
                R[j] = [(x - a * y) % p for x, y in zip(R[j], R[i])]
    return d, R


def evalg(G, p):
    """Return the coordinate projections and wedge matrix of an oriented circuit."""
    n = len(G)
    I = list(range(n))
    ij = list(combinations(I, 2))

    @lru_cache(None)
    def P(w):
        J = [i for i in I if w >> i & 1]
        d, R = eliminate([[G[i][j] for j in J] + G[i] for i in J], p)
        if d == 0:
            raise ValueError(w)
        Q = [[0] * n for i in I]
        for i, r in zip(J, R):
            Q[i] = r[len(J) :]
        return Q

    def M(c):
        A = [[0] * len(ij) for _ in ij]
        for x, y in edges(c):
            L = P(min(x, y))
            U = P(max(x, y))
            for a, (i, j) in enumerate(ij):
                for b, (k, l) in enumerate(ij):
                    z = L[i][k] * (U[j][l] - L[j][l]) - L[j][k] * (U[i][l] - L[i][l])
                    A[a][b] = (A[a][b] + (1 if x < y else -1) * z) % p
        return A

    return P, M


def check_matrix():
    p = 101
    G = [[pow(3, i * j, p) for j in range(N)] for i in range(N)]
    P, M = evalg(G, p)
    for w in range(1 << N):
        P(w)
    A, H = M(B), M(h)
    d1 = eliminate(A, p)[0]
    d2 = eliminate([[(x - y) % p for x, y in zip(r, s)] for r, s in zip(A, H)], p)[0]
    check((d1, d2) == (51, 99), "determinants")
    print("All principal blocks passed. Determinants modulo 101:", d1, d2)
    count = 0
    for i, j in combinations(BITS, 2):
        for u in range(1 << N):
            if u & (i | j):
                continue
            Q = M(list(face(u, i, j)))
            v = next((row for row in Q if any(row)), None)
            if v is not None:
                a = next(k for k, x in enumerate(v) if x)
                for row in Q:
                    check(
                        all((x * v[a] - y * row[a]) % p == 0 for x, y in zip(row, v)),
                        "square rank",
                    )
            count += 1
    check(count == 672, "square count")
    print("Rank at most one on all 672 ordinary squares modulo 101.")


def check_ordinary():
    R = Counter()
    signed = Counter()
    for f in data["ordinary"]:
        i, j = sorted((f[0] ^ f[1], f[1] ^ f[2]))
        v = face(min(f), i, j)
        check(len(f) == 4 and set(v) == set(f), "ordinary face")
        d = 1 if v[(v.index(f[0]) + 1) % 4] == f[1] else -1
        R[min(f), i, j] += d
        key = (i.bit_length() - 1, j.bit_length() - 1)
        check(key not in signed, "pair repeated")
        signed[key] = d
    check(d2(R) == boundary(h), "ordinary replacement")
    check(sum(signed.values()) == 9 and len(signed) == 13, "replacement size")
    check(
        {e for e, c in signed.items() if c < 0} == {(0, 4), (2, 5)},
        "negative directions",
    )
    print("Ordinary replacement passed with 11 positive and two negative faces.")


if __name__ == "__main__":
    check_patch()
    counts = [verify(P) for P in range(1, FULL + 1)]
    print("All 127 signed fillings of B_7 - h passed.")
    print("Largest negative multiplicity in this construction:", max(counts))

    check_matrix()
    check_ordinary()
