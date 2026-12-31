"""Exact auxiliary checks for Oblique paths and folded lines for circle fillings.

Python 3.9+ standard library. The geometric arguments and continuum
inequalities are in the paper. No sampled heights or floating point.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial


def matchings(labels):
    if not labels:
        yield ()
        return
    for j in range(1, len(labels)):
        for rest in matchings(labels[1:j] + labels[j+1:]):
            yield ((labels[0], labels[j]),) + rest


def cycles(perm):
    left = set(perm)
    assert left == set(range(len(perm)))
    out = []
    while left:
        x = min(left)
        cycle = []
        while x in left:
            cycle.append(x)
            left.remove(x)
            x = perm[x]
        assert x == cycle[0]
        out.append(tuple(cycle))
    return tuple(out)


def pairing(pairs):
    result = [None] * 8
    for a, b in pairs:
        result[a], result[b] = b, a
    return result


def canonical(pairs):
    def transform(s, t):
        return tuple(sorted(tuple(sorted((s*x+t) % 8 for x in pair)) for pair in pairs))
    return min(transform(s, t) for s in (-1, 1) for t in range(8))


A = ((0, 2), (1, 3), (4, 6), (5, 7))
B = ((0, 2), (1, 4), (3, 6), (5, 7))
C = ((0, 2), (1, 5), (3, 6), (4, 7))
D = ((0, 4), (1, 5), (2, 6), (3, 7))


def check_diagrams():
    pairs = tuple(matchings(tuple(range(8))))
    assert len(pairs) == len(set(pairs)) == 105
    selected = [p for p in pairs if len(cycles([(i+1) % 8 for i in pairing(p)])) == 1]
    assert Counter(map(canonical, selected)) == {A: 4, B: 8, C: 8, D: 1}
    assert cycles([(i+4) % 8 for i in pairing(A)]) == ((0, 6), (1, 7), (2, 4), (3, 5))
    assert cycles([(i+4) % 8 for i in pairing(B)]) == ((0, 6, 7, 1), (2, 4, 5, 3))
    print("105 labeled matchings, 21 of genus two, orbit sizes 4, 8, 8, 1.")
    print("A and B have only even regular vertical returns.")


def scalar_checks():
    # Machin's identity with alternating series bounds.
    def atan_bounds(x):
        terms = [(-1)**k*x**(2*k+1)/(2*k+1) for k in range(8)]
        return sum(terms), sum(terms[:-1])

    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    lo, hi = Q("3.14"), Q(22, 7)
    assert lo < 16*a-4*d < 16*b-4*c < hi
    low, high = Q("0.79"), Q("0.80")
    v = Q(11, 29)
    s = 2*sum(v**(2*j+1)/(2*j+1) for j in range(3))
    assert low < s < s+2*v**7/(7*(1-v*v)) < high
    t, h = Q(17, 20), Q(3, 4)
    assert sum(t**k/factorial(k) for k in range(5)) > 1+1/h
    alpha, delta = Q(9, 20), Q(11, 20)
    assert (1-lo/4)*(1+h) < Q(".377")
    assert delta*(t+low)/(1+delta*h) > Q(".638")
    assert (high-delta-delta**2/2)/(2*delta**2) < Q(".164")
    assert (high-delta)/(2*delta) < Q(".228")
    assert high+Q(".164") == Q(".964")
    assert Q(".638")-Q(".228") == Q(".410")
    assert 3-2*Q(".964") == Q("1.072") > Q("1.07")
    assert 2*Q(".410")-Q(".377")-Q(1, 3) > 0
    assert hi**2*delta**2/12*(1+hi**2/(16*low**2)) < Q(1, 2)
    assert hi**2/64+hi**2*delta**2/48*(1+hi**2/(4*low**2)) < Q(".464")
    assert 4*min(2*Q(9, 160), Q(9, 40)) == alpha
    assert Q(9, 160) < Q(3, 50)
    assert t/alpha < 2
    assert 1+hi**4/192 < 2+lo**4/384
    assert 2+hi**4/384 < lo**2/(4*Q("1.07"))

    def f(x):
        return x+(1+hi**2/12)/x

    assert max(f(1), f(2)) < Q("2.92") < lo/Q("1.07")
    assert max(f(2), f(8*t/lo)) < Q("3.02") < lo/Q("1.035")
    assert 1+lo/2+(lo/2)**2/2 > 3
    print("Sections 5 and 6 arithmetic verified with rational bounds.")


def check_centers():
    for pairs, edges, shift, mean_square in [
        (B, (1, 3, 4, 6), 0, Q(1, 4)),
        (C, (1, 3, 5, 6), Q(1, 4), Q(3, 16)),
    ]:
        p = pairing(pairs)
        assert all(p[edges[i]] == edges[i+2] for i in (0, 1))
        bottom = [x+shift for x in (1, 3, 5, 7)]
        top = [e+Q(1, 2) for e in edges]
        assert sum((x-y)**2 for x, y in zip(bottom, top))/4 == mean_square
        assert min(b-a for a, b in zip(top, top[1:]+[top[0]+8])) >= 2*Q(9, 20)
        # Each constraint below is affine in u. Test both endpoints.
        for u in (0, Q(1, 2)):
            if pairs == B:
                bottom = [1, 3, 5, 7]
                top = [1+u, 3+u, 5-u, 7-u]
            else:
                bottom = [Q("1.5"), 3, Q("5.5"), 7]
                top = [Q("1.5"), 3+u, Q("5.5"), 7-u]
            for pts in (bottom, top):
                assert all(b-a >= 2*u for a, b in zip(pts, pts[1:]+[pts[0]+8]))
            for i in (0, 1):
                assert bottom[i+2] == bottom[i]+4
                assert top[i+2]+top[i] == edges[i+2]+edges[i]+1
            for x, y, e in zip(bottom, top, edges):
                assert abs(x-y) <= u and e+u <= y <= e+1-u
    print("B and C centers, widths, shifts and reflections verified.")


# In g the low bit represents r, the high bit s. P crosses the slit.
sheets = tuple(product(range(2), range(4)))


def transition(state, wall):
    j, g = state
    return {"X": (j, g ^ 1), "Y": (j, g ^ (3-j)),
            "U": (1-j, g), "P": (1-j, g ^ 2)}[wall]


def walk(state, word):
    for wall in word:
        state = transition(state, wall)
    return state


def coordinate(state, u):
    j, g = state
    v = u if j == 0 else 2-u
    if g & 2:
        v = 4-v
    if g & 1:
        v += 4
    return v % 8


def check_sheets():
    for wall in "XYUP":
        assert {transition(v, wall) for v in sheets} == set(sheets)
        assert all(v != transition(v, wall) and walk(v, wall*2) == v for v in sheets)
    p = pairing(A)
    for v in sheets:
        assert coordinate(v, 0) == coordinate(transition(v, "Y"), 0)
        assert coordinate(v, 1) == coordinate(transition(v, "U"), 1)
        # Two interior tests determine each affine edge map in units pi/4.
        for u in (Q(1, 3), Q(2, 3)):
            x = coordinate(v, u)
            assert coordinate(transition(v, "X"), u) == (x+4) % 8
            e = int(x)
            assert coordinate(transition(v, "P"), 1-u) == p[e]+1-(x-e)
    # The slit divides the sectors at q.
    for w1, w2, size in [("X", "Y", 4), ("X", "U", 4), ("Y", "PUP", 8)]:
        for v in sheets:
            orbit = {v}
            for _ in range(8):
                orbit |= {walk(a, b) for a in orbit for b in (w1, w2)}
            assert len(orbit) == size
    print("Eight-sheet transition rules verified against A and all three corners.")


def check_lifts():
    # X is mandatory and commutes with every other step. Each Y-to-Y
    # arc has a slit parity and a free U switch commuting with the slit.
    # We can put X first and represent each arc by P^parity U^choice.
    count = 0
    for a, b in product(range(2), repeat=2):
        states = list(sheets)
        for event in "XY" + "P"*a + "U"*(1-a) + "Y" + "P"*b + "U"*(1-b):
            states = [transition(v, event)
                      if event != "Y" or v[0] == 0 or (1+a+b) % 2 else v
                      for v in states]
            assert set(states) == set(sheets)
        assert states == list(sheets)
        count += len(states)
    assert count == 32
    print("32 lift checks passed, covering all starting sheets and slit parities.")


def check_split():
    # Section 10. Products act from left to right in chronological order.
    ids = tuple(range(8))

    def trans(*pairs):
        p = list(ids)
        for a, b in pairs:
            p[a], p[b] = b, a
        return tuple(p)

    def mul(*word):
        result = ids
        for step in word:
            result = tuple(step[x] for x in result)
        return result

    X = tuple((i+4) % 8 for i in ids)
    Y = trans((0, 1), (2, 3), (4, 5), (6, 7))
    U = trans((1, 2), (3, 4), (5, 6), (7, 0))
    p = trans((1, 3), (2, 4))
    q = trans((5, 7), (6, 0))
    order = ((0, 0), (0, 3), (1, 3), (1, 1), (0, 1), (0, 2), (1, 2), (1, 0))
    for label, perm in zip("XYUP", (X, Y, U, mul(p, q))):
        assert tuple(order.index(transition(v, label)) for v in order) == perm
    assert mul(Y, U, Y, U) == X
    assert mul(X, p, X) == q and mul(X, Y, X) == Y and mul(X, U, X) == U
    G = (ids, p, q, mul(p, q))
    assert all(mul(g, U, g) == U for g in G)

    def correction(m):
        b1, b2 = trans((2, 3)), trans((6, 7))
        u1, u2 = trans((1, 2), (3, 4)), trans((5, 6), (7, 0))
        assert mul(b1, u1, b1) == p and mul(b2, u2, b2) == q
        e, f = G.index(m) & 1, G.index(m) >> 1
        return (mul(b1 if e else ids, b2 if f else ids),
                mul(ids if e else u1, ids if f else u2))

    def allowed(step, side):
        return set(step) == set(ids) and all(step[i] in (i, side[i]) for i in ids)

    for a, b in product(G, repeat=2):
        end, mid = correction(mul(a, b))
        assert allowed(end, Y) and allowed(mid, U)
        assert mul(end, a, mid, b, end) == U
    # Put X into one of the four gaps of Y U Y U. Five slit products
    # suffice, since each gap reduces to a single member of G except
    # for the gap containing X, with a product on each side of X.
    count = 0
    for gap in range(4):
        for g0, g1, g2, g3, extra in product(G, repeat=5):
            raw = [g0, g1, g2, g3]
            moved = list(raw)
            moved[gap] = mul(raw[gap], X, extra, X)
            for j in range(gap+1, 4):
                moved[j] = mul(X, raw[j], X)
            c, m1 = correction(mul(moved[0], moved[1]))
            d, m2 = correction(mul(moved[2], moved[3]))
            switches = [mul(X, d, X, Y, c), m1, mul(c, Y, d), m2]
            word = []
            for j, (wall, step) in enumerate(zip((Y, U, Y, U), switches)):
                if j > gap:
                    step = mul(X, step, X)
                assert allowed(step, wall)
                word.extend((step, raw[j]))
                if j == gap:
                    word.extend((X, extra))
            assert mul(*word) == ids
            count += 1
    assert count == 4096
    print("All 4096 reduced crossing patterns in Section 10 close on all eight sheets.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    check_diagrams()
    scalar_checks()
    check_centers()
    check_sheets()
    check_lifts()
    check_split()
