"""Exact finite examples for Sections 2 and 9. No mathematical result relies on this script."""
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from functools import lru_cache

V = range(4)
edges = tuple(combinations(V, 2))

def spanning_trees():
    for tree in combinations(edges, 3):
        parts = []
        for edge in tree:
            side = {edge[0]}
            for _ in V:
                for a, b in tree:
                    if (a, b) != edge and (a in side or b in side):
                        side.update([a, b])
            if edge[1] in side:
                break
            parts.append((edge, tuple(side)))
        else:
            yield parts

trees = list(spanning_trees())
assert len(trees) == 16

def to_integer(m, denominator):
    n = m % denominator
    return min(n, denominator - n)

def run(points, denominator):
    dist = [[max(abs(u-v) for u, v in zip(x, y)) for y in points] for x in points]
    @lru_cache(None)
    def delta(weights):
        # Values are multiplied by the denominator throughout.
        assert sum(weights) % denominator == 0
        return min(sum(dist[i][j] * to_integer(sum(weights[k] for k in side), denominator)
                       for (i, j), side in tree) for tree in trees)

    count = 0
    for p in product(range(denominator+1), repeat=4):
        if sum(p) != denominator:
            continue
        count += 1
        mean = [sum(p[i] * dist[i][j] for i in V) for j in V]
        assert sum(p[j] * mean[j] for j in V) <= 2*denominator*delta(p)
        assert delta(p) <= min(mean)

    # Test the transport identity by comparing with optimal matching.
    # Also check the expected grid cost for every integer offset pair.
    # Half-integer walls avoid ties. For integral positions these
    # offset samples give the exact continuous mean over a full period.
    length = 5
    partitions = []
    for offsets in product(range(length), repeat=2):
        partitions.append([tuple((y[i]-offsets[i])//length for i in range(2))
                           for y in points])
    half = denominator//2
    for p in product(range(-half, half+1), repeat=4):
        if sum(p) != 0 or sum(abs(x) for x in p)>denominator:
            continue
        count += 1
        left = [i for i in V for _ in range(p[i])]
        right = [i for i in V for _ in range(-p[i])]
        match = min(sum(dist[i][j] for i, j in zip(left, perm))
                    for perm in permutations(right))
        assert delta(p) == match
        total = 0
        for cells in partitions:
            by_cell = {}
            for cell, weight in zip(cells, p):
                by_cell[cell] = by_cell.get(cell, 0) + weight
            total += sum(abs(x) for x in by_cell.values())
        assert Q(total, len(partitions)) <= Q(4*match, length)
    return count

cases = sum(run(metric, d) for metric in (
    [(0, 0), (2, 0), (4, 2), (1, 6)],
    [(1, 2), (2, 1), (3, 2), (2, 3)],
    [(-3, 2), (-1, 2), (0, 2), (5, 2)]
) for d in (2, 3, 4, 5, 6, 7, 8))
print("Forest, transport and grid examples passed for", cases, "weighted fibers")
