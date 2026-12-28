"""Independent verification via ordered antiperiodic words and complex principal minors."""

import json, itertools, math
from pathlib import Path
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without Python optimization flags.")
data = json.loads(Path(__file__).with_name("tables.json").read_text())
weights = {tuple(x): y for x, y in data["weights"]}


@lru_cache(None)
def evaluate(k):
    m = len(k)
    letters = [i for i, n in enumerate(k) for _ in range(n)]
    whole = [(-1) ** i for i in letters]
    whole += [-s for s in whole]
    v = [0] * m
    for j, i in enumerate(letters):
        a = j
        while whole[(a - 1) % 32] == whole[a % 32]:
            a -= 1
        key = tuple(
            len(list(w))
            for s, w in itertools.groupby(whole[t % 32] for t in range(a, a + 16))
        )
        v[i] += weights[key][j - a]
    return v


@lru_cache(None)
def perms(i):
    a = []
    for p in itertools.permutations(range(i)):
        parity = sum(p[b] > p[c] for b in range(i) for c in range(b + 1, i))
        count = sum(j != t for j, t in enumerate(p))
        # Permutations with odd off-diagonal count cancel in inverse pairs.
        if count % 2 == 0:
            a.append((p, (-1) ** (parity + count // 2)))
    return a


def check(k, diagonal):
    # Test the complex Hermitian matrix with diagonal d and imaginary
    # off-diagonal entries i*T. The real block test is equivalent up to conjugation.
    m = len(k)
    S = range(m)
    T = [[0] * m for _ in S]
    for i in S:
        p = list(k)
        p[i] += 1
        for j, z in enumerate(evaluate(tuple(p))):
            for a, s in [((i + 1) % m, 4), ((i - 1) % m, -4)]:
                T[a][j] += s * z
                T[j][a] -= s * z
    for a in S:
        T[a][a] = diagonal[a]
    assert sum(diagonal) < 3074000000
    for d in range(1, m + 1):
        val = sum(s * math.prod(T[j][a] for j, a in enumerate(p)) for p, s in perms(d))
        assert val > 0, (k, d, val)


assert sum(weights[(16,)]) == 10**9
for k, d in data["diagonal"]:
    check(k, d)
print(
    len(data["diagonal"]),
    "Hermitian matrices checked, sign lists:",
    evaluate.cache_info(),
)
