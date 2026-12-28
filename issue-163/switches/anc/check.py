"""Verify the degree 16 inequality by integer arithmetic. Use Python 3.9 or newer."""

from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

D = 16
R = 10**9
BOUND = 3074000000
DATA = json.loads(Path(__file__).with_name("tables.json").read_text(encoding="ascii"))


def table(name):
    ans = {}
    for key, row in DATA[name]:
        assert all(type(x) is int for x in key + row)
        k = tuple(key)
        assert k not in ans
        ans[k] = row
    return ans


def compositions(total, m, minimum=0):
    n = total - m * minimum
    for c in combinations(range(1, n + m), m - 1):
        yield tuple(b - a - 1 + minimum for a, b in zip((0,) + c, c + (n + m,)))


W = table("weights")
DIAG = table("diagonal")
assert set(W) == {k for m in [1, 3, 5] for k in compositions(D, m, 1)}
assert set(DIAG) == {k for m in [3, 5] for k in compositions(D - 1, m)}
assert all(len(W[k]) == k[0] for k in W)
assert all(abs(w) <= R for row in W.values() for w in row)
assert sum(W[(D,)]) == R


@lru_cache(None)
def coeff(k):
    """Add marked sample weights on each interval, including empty intervals."""
    m = len(k)
    ix = [i for i in range(m) for _ in range(k[i])]
    assert len(ix) == D
    # Compare each sampled sign with its predecessor in the lifted ordering.
    starts = [j for j in range(D) if (ix[j] - ix[j - 1] + (m if j == 0 else 0)) % 2]
    assert len(starts) in (1, 3, 5)
    out = [0] * m
    for h, start in enumerate(starts):
        cut = starts[h:] + [s + D for s in starts[: h + 1]]
        run = tuple(b - a for a, b in zip(cut, cut[1:]))
        for t, w in enumerate(W[run]):
            out[ix[(start + t) % D]] += w
    return tuple(out)


def positive(matrix):
    """Symmetric fraction-free elimination, testing successive leading minors."""
    assert all(x == list(y) for x, y in zip(matrix, zip(*matrix)))
    last = 1
    while matrix:
        p = matrix[0][0]
        assert p > 0
        rest = []
        for row in matrix[1:]:
            newrow = []
            for a, b in zip(row[1:], matrix[0][1:]):
                q, rem = divmod(p * a - row[0] * b, last)
                assert rem == 0
                newrow.append(q)
            rest.append(newrow)
        matrix, last = rest, p


def verify(k):
    m = len(k)
    I = range(m)
    X = [coeff(tuple(k[j] + int(i == j) for j in I)) for i in I]
    # G is 2R times the coefficient of the unsymmetrized derivative.
    G = [[D * (X[i - 1][j] - X[(i + 1) % m][j]) for j in I] for i in I]
    skew = [[G[i][j] - G[j][i] for j in I] for i in I]
    d = DIAG[k]
    assert len(d) == m and sum(d) <= BOUND
    diag = [[4 * d[i] * int(i == j) for j in I] for i in I]
    positive(
        [diag[i] + skew[i] for i in I] + [[-x for x in skew[i]] + diag[i] for i in I]
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization flags.")
    for m in [3, 5]:
        keys = list(compositions(D - 1, m))
        for k in keys:
            verify(k)
        print(
            "Intervals",
            m,
            "positive matrices",
            len(keys),
            "largest diagonal sum",
            max(sum(DIAG[k]) for k in keys),
            "/",
            R,
        )
    # pi > 3.14159 by the alternating arctangent series and Machin's identity.
    from fractions import Fraction as F

    def atan(q, terms):
        return sum(F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(terms))

    assert 16 * atan(5, 6) - 4 * atan(239, 3) > F(314159, 100000)
    assert 2 * F(314159, 100000) ** 2 > F(642, 100) * F(BOUND, R)
    print("All checks passed. The five-interval area is greater than 6.42.")
