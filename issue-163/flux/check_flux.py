#!/usr/bin/env python3
"""Exact finite checks and polygonal examples for Signed areas of cuts.

Python >=3.9. This is a checker for rational cut data and elementary identities.
It does not determine the existential thresholds, uniformize a surface, validate
geometric realization, or verify any compactness argument.
"""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
import argparse
import json


def linf(p, q):
    assert len(p) == len(q)
    return max(abs(a-b) for a, b in zip(p, q))


def distance(x, y):
    """Bounded Lipschitz tests with |phi|<=1 correspond to the truncated cost."""
    return min(Q(2), linf(x[0], y[0])+linf(x[1], y[1]))


def exact_bl(atoms):
    """Solve a rational circulation problem. Check primal and dual explicitly.

    atoms maps (disk point, profile) to signed mass. A flow moves positive
    atoms to negative ones. Reverse residual edges cancel earlier transports.
    Every augmentation reduces the remaining supply by at least one unit
    of a common denominator. This algorithm is intended for small inputs.
    """
    nodes = sorted(x for x in atoms if atoms[x])
    m = len(nodes)
    if not m:
        return Q(0)
    mass = [Q(atoms[x]) for x in nodes]
    assert sum(mass) == 0
    rem = mass[:]
    costs = [[distance(x, y) for y in nodes] for x in nodes]
    flow = [[Q(0)]*m for _ in nodes]
    while any(x > 0 for x in rem):
        start = next(i for i in range(m) if rem[i] > 0)
        edges = [(i, j, costs[i][j], False) for i in range(m)
                 for j in range(m) if i != j]
        edges += [(j, i, -costs[i][j], True) for i in range(m)
                  for j in range(m) if flow[i][j]]
        # Initialize with direct paths, then apply Bellman-Ford.
        d = costs[start][:]
        for _ in range(m-1):
            changed = False
            for i, j, cost, _rev in edges:
                if d[i]+cost < d[j]:
                    d[j] = d[i]+cost
                    changed = True
            if not changed:
                break
        assert d[start] == 0
        tight = [[] for _ in nodes]
        for i, j, cost, rev in edges:
            assert d[j] <= d[i]+cost
            if d[j] == d[i]+cost:
                tight[i].append((j, rev))
        end = min((i for i in range(m) if rem[i] < 0), key=d.__getitem__)
        prev = {start: None}
        queue = deque([start])
        while end not in prev:
            i = queue.popleft()
            for j, rev in tight[i]:
                if j not in prev:
                    prev[j] = (i, rev)
                    queue.append(j)
        path = []
        j = end
        amount = min(rem[start], -rem[end])
        while j != start:
            i, rev = prev[j]
            if rev:
                amount = min(amount, flow[j][i])
            path.append((i, j, rev))
            j = i
        assert amount > 0
        for i, j, rev in path:
            if rev:
                flow[j][i] -= amount
            else:
                flow[i][j] += amount
        rem[start] -= amount
        rem[end] += amount

    # The negative of the last distance potential is optimal. Center it.
    phi = [(max(d)+min(d))/2-v for v in d]
    primal = Q(0)
    for i in range(m):
        assert sum(flow[i])-sum(row[i] for row in flow) == mass[i]
        assert abs(phi[i]) <= 1
        for j in range(m):
            assert flow[i][j] >= 0 and abs(phi[i]-phi[j]) <= costs[i][j]
            primal += flow[i][j]*costs[i][j]
    dual = sum(x*y for x, y in zip(phi, mass))
    assert primal == dual
    return primal


def periods(loop):
    """Integral of p_j dp_k on a rational polygon, closed implicitly."""
    assert loop and len(loop[0]) >= 2
    pairs = list(combinations(range(len(loop[0])), 2))
    out = {a: Q(0) for a in pairs}
    cone = out.copy()
    p = loop[0]
    for x, y in zip(loop, loop[1:]+loop[:1]):
        assert len(x) == len(y) == len(p)
        for j, k in pairs:
            out[j, k] += (x[j]+y[j])*(y[k]-x[k])*Q(1, 2)
            cone[j, k] += ((x[j]-p[j])*(y[k]-p[k])
                           - (x[k]-p[k])*(y[j]-p[j]))*Q(1, 2)
    assert cone == out
    return out


def analyze(cuts):
    """Each cut is (positive center, negative center, polygon starting at p_i)."""
    measures = defaultdict(lambda: defaultdict(Q))
    total = direct = Q(0)
    width = None
    for plus, minus, loop in cuts:
        assert len(plus) == len(minus) == 2
        assert all(sum(a*a for a in z) < 1 for z in (plus, minus))
        vals = periods(loop)
        if width is None:
            width = len(loop[0])
        assert len(loop[0]) == width
        p = loop[0]
        v = sum(linf(x, y) for x, y in zip(loop, loop[1:]+loop[:1]))
        diameter = max(linf(x, y) for x, y in product(loop, repeat=2))
        size = max(map(abs, vals.values()))
        assert size <= v*diameter and 2*diameter <= v
        total += size
        direct += linf(plus, minus)*size
        for pair, val in vals.items():
            measures[pair][plus, p] += val
            measures[pair][minus, p] -= val
    norms = {pair: exact_bl(atoms) for pair, atoms in measures.items()}
    best = max(norms.values(), default=Q(0))
    assert best <= direct <= 2*total
    return total, direct, best


def family(k):
    m = k*k
    h = Q(1, 8*k)
    a = Q(1, 4*k)
    loop = [(Q(0), Q(0)), (a, Q(0)), (a, a), (Q(0), a)]
    cuts = []
    for i, j in product(range(k), repeat=2):
        x = Q(-5, 8)+Q(i, 4*k)
        y = Q(-1, 8)+Q(j, 4*k)
        cuts.append(((x, y), (x+1, y), loop))
        cuts.append(((x+1, y+h), (x, y+h), loop))
    return cuts


def read_cuts(path):
    def vector(v):
        return tuple(Q(x) for x in v)
    with open(path, encoding="utf-8") as stream:
        data = json.load(stream, parse_float=Q)
    return [(vector(c["plus"]), vector(c["minus"]),
             [vector(p) for p in c["loop"]]) for c in data]

def add_monomial(poly, coeff, *letters):
    poly[tuple(sorted(letters))] += coeff


def minor_identity(size):
    # det(sum l_i b_i b_i^T) - sum_{i<k} l_i l_k det(b_i,b_k)^2,
    # with x_i and y_i denoting the two entries of b_i.
    residual = defaultdict(int)
    for i, k in product(range(size), repeat=2):
        u, v = f"l{i}", f"l{k}"
        x, y, z, w = f"x{i}", f"y{i}", f"x{k}", f"y{k}"
        add_monomial(residual, 1, u, v, x, x, w, w)
        add_monomial(residual, -1, u, v, x, y, z, w)
    for i, k in combinations(range(size), 2):
        u, v = f"l{i}", f"l{k}"
        x, y, z, w = f"x{i}", f"y{i}", f"x{k}", f"y{k}"
        add_monomial(residual, -1, u, v, x, x, w, w)
        add_monomial(residual, 2, u, v, x, w, z, y)
        add_monomial(residual, -1, u, v, z, z, y, y)
    assert not any(residual.values())


def ellipse_derivative():
    # M=[[a,b],[b,c]], v=(x,y). Differentiate det((1-t)M+t vv^T)
    # at zero and compare with v^T adj(M) v - 2 det M.
    a, b, c, x, y = "abcxy"
    diff = defaultdict(int)
    for u, v, e, f, sign in [(a, c, x, x, 1), (c, a, y, y, 1),
                              (b, b, x, y, -2)]:
        add_monomial(diff, sign, v, e, f)
        add_monomial(diff, -sign, v, u)
    for coeff, factors in [(-1, "cxx"), (2, "bxy"), (-1, "ayy"),
                            (2, "ac"), (-2, "bb")]:
        add_monomial(diff, coeff, *factors)
    assert not any(diff.values())
    # Test the metric 2M for a contact configuration with three active
    # covectors (1,0), (0,1), (1,1), each with weight 1/3.
    for u, v in [(1, 0), (0, 1), (1, 1)]:
        assert u*u - u*v + v*v == 1  # (2M)^-1 quadratic form
    assert 4 * (Q(2, 3)**2 - Q(1, 3)**2) == Q(4, 3)


def run():
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cuts", help="Optional JSON list of polygonal cuts")
    args = parser.parse_args()
    for n in (2, 3, 4, 5, 8, 16, 32, 64):
        minor_identity(n)
    ellipse_derivative()
    print("Weighted minor expansion through size 64 and ellipse derivative OK")
    for a, b in product(range(33), repeat=2):
        assert a+b-abs(a-b) == 2*min(a, b)
        for c, d in ((2, 1), (4, 8), (0, 2), (0, 0)):
            assert min(a, b)+min(c, d) <= min(a+c, b+d)
    print("Opposite sheet count and refinement checks OK")
    bow = [(0, 0), (1, 1), (0, 1), (1, 0)]
    assert periods(bow)[0, 1] == 0
    # A shortest augmenting path must be able to change an earlier match.
    # Positive positions -3/10 and 0. Negatives -9/10 and -1/5.
    # A greedy first step costs 1/10 and would leave a 9/10 trip.
    pts = [Q(-3, 10), Q(0), Q(-9, 10), Q(-1, 5)]
    assert exact_bl({((p, Q(0)), (Q(0), Q(0))): Q(m)
                     for p, m in zip(pts, (1, 1, -1, -1))}) == Q(4, 5)
    assert exact_bl({((Q(0), Q(0)), (Q(m), Q(0))): Q(m)
                     for m in (1, -1)}) == 2
    print("Zero signed area, residual paths and bounded potential OK")
    print(" k   cuts    sum s_i     direct    signed BL")
    for k in (1, 2, 3, 4):
        cuts = family(k)
        costs = analyze(cuts)
        assert costs == (Q(1, 8), Q(1, 8), Q(1, 64*k))
        print(f"{k:2d} {len(cuts):6d}"+''.join(f"{str(c):>12}" for c in costs))
    # Swapping orientation and reversing a loop around its marked vertex
    # represents exactly the same cut.
    cuts = family(2)
    assert analyze([(b, a, x[:1]+x[:0:-1]) for a, b, x in cuts]) == analyze(cuts)
    print("Orientation invariance and paired area checks OK")
    if args.cuts:
        results = analyze(read_cuts(args.cuts))
        print("Input: sum of maxima, direct upper bound, signed BL =", *results)


if __name__ == "__main__":
    run()
