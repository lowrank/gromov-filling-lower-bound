"""Reproduce the finite counts and scalar estimates in the paper.

Run with Python 3 and assertions enabled. No third-party dependencies.
The topological, geometric and analytic proofs are in the paper.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def matchings(n):
    """Generate all fixed-point-free involutions exactly once."""
    partner = [-1] * n

    def choose(j):
        while j < n and partner[j] >= 0:
            j += 1
        if j == n:
            yield tuple(partner)
            return
        for k in range(j + 1, n):
            if partner[k] == -1:
                partner[j], partner[k] = k, j
                yield from choose(j + 1)
                partner[j] = partner[k] = -1

    yield from choose(0)


def relabel(r, slits, sign, shift):
    """Reflecting an interval sends its left endpoint to a right endpoint."""
    n = len(r)
    q = [0] * n
    delta = shift - (1 - sign) // 2
    for j, k in enumerate(r):
        q[(sign*j + delta) % n] = (sign*k + delta) % n
    pairs = [tuple(sorted((sign*i + shift) % n for i in pair)) for pair in slits]
    return tuple(q), tuple(sorted(pairs))


def orbit(r, slits=()):
    return {relabel(r, slits, s, t) for s in (1, -1) for t in range(len(r))}


def vertices(r):
    """Test both matching equations at all endpoints. Return opposite pairs."""
    n = len(r)
    for j, k in enumerate(r):
        left = (r[j-1] + 1) % n
        if k == left or (r[k-1] + 1) % n != r[left]:
            return None
    available = set(range(n))
    groups = []
    while available:
        j = min(available)
        k, left = r[j], (r[j-1] + 1) % n
        opp = r[left]
        v = {j, k, left, opp}
        assert len(v) == 4 and v <= available
        assert (opp-j) % n not in (1, n-1)
        available -= v
        groups.append(((j, opp), (k, left)))
    return groups


def check_presentations():
    count = 0
    passed = set()
    seen = set()
    marked = set()
    bases = []
    for r in matchings(16):
        count += 1
        cells = vertices(r)
        if cells is None:
            continue
        passed.add(r)
        if r in seen:
            continue
        bases.append(r)
        seen.update(p for p, _ in orbit(r))
        assert len(cells) == 4
        for two in combinations(cells, 2):
            for slits in product(*two):
                marked.add(min(orbit(r, slits)))
    assert count == 2027025
    assert seen == passed and len(passed) == 1680
    assert len(bases) == 70 and len(marked) == 1323
    sizes = Counter(len(orbit(*v)) for v in marked)
    assert sizes == {8: 2, 16: 123, 32: 1198}
    assert sum(n*k for n, k in sizes.items()) == 24*len(passed) == 40320
    for r, pairs in marked:
        groups = vertices(r)
        ids = [next(i for i, g in enumerate(groups)
                    if any(set(p) == set(pair) for p in g)) for pair in pairs]
        assert len(set(ids)) == 2
    print("Genus two: 2027025 tested, 1680 matchings, 70 dihedral classes.")
    print("40320 marked presentations, 1323 classes with orbit counts", dict(sizes))

    # For equally spaced endpoints, use rational one-sided bounds on
    # sin^2(k*pi/16) = (1-cos(k*pi/8))/2 and the half-angle formulas.
    hi = Q("1.415")
    lo = Q("1.414")
    assert lo**2 < 2 < hi**2
    assert (2+hi)/4 < Q(".9241")**2
    assert (2-lo)/4 < Q(".383")**2
    cos_upper = [1, Q(".9241"), hi/2, Q(".383"), 0, 0, 0, 0, 0]
    minimizers = []
    for r in bases:
        k = sorted(abs((j-i)-8) for i, j in enumerate(r) if i < j)
        if k == [0]*4 + [2]*4:
            minimizers.append(r)
        else:
            assert sum(1-cos_upper[i] for i in k)/Q(16) > (2-lo)/8
    extremal = tuple((j+8+(-2, 0, 2, 0)[j % 4]) % 16 for j in range(16))
    assert len(minimizers) == 1 and (extremal, ()) in orbit(minimizers[0])
    print("Unique equal-length minimizing matching, minimum (2-sqrt(2))/8.")


def word_matching(w):
    return tuple(next(k for k, a in enumerate(w) if a == letter and j != k)
                 for j, letter in enumerate(w))


def check_words():
    words = ("aabbcc", "aabccb", "abacbc", "aabcbddc", "abacdbdc")
    sizes = [2, 3, 3, 8, 4]
    # Signed coefficients for pair translations minus pi.
    expected = (("-bc", "-ac", "-ab"), ("-bc", "-a+c", "-ab"),
                ("-c", "", "-a"), ("-bcd", "-ad", "-a+d", "-abc"),
                ("-cd", "", "-a+d", "-ac"))
    for n in (6, 8):
        keep = set()
        for r in matchings(n):
            reach = {0}
            for _ in range(n):
                reach |= {r[i] for i in reach} | {(r[i-1]+1) % n for i in reach}
            if (n == 6 and len(reach) == 6) or (n == 8 and vertices(r)):
                keep.add(r)
        for w, number, row in zip(words, sizes, expected):
            if len(w) != n:
                continue
            r = word_matching(w)
            labels = {p for p, _ in orbit(r)}
            assert len(labels) == number and labels <= keep
            keep -= labels
            alphabet = sorted(set(w))
            for c, expr in zip(alphabet, row):
                j = w.index(c)
                vec = {x: w[j:r[j]].count(x)-1 for x in alphabet}
                coeff = dict.fromkeys(alphabet, 0)
                for marker in expr:
                    if marker in "+-":
                        sign = 1 if marker == "+" else -1
                    else:
                        coeff[marker] = sign
                assert coeff == vec
            # A long letter excludes every other long letter occurring in
            # its translation error if all terms have the same sign.
            for size in range(1, len(alphabet)+1):
                for long in combinations(alphabet, size):
                    if any(c in long and "+" not in expr and set(long) & set(expr)
                           for c, expr in zip(alphabet, row)):
                        continue
                    kept = "".join(c for c in w if c in long)
                    assert size <= 2 and kept == kept[:size]*2
        assert not keep
    print("Genus one: all five words and their translation coefficients verified.")


def exp_lower(x):
    """A positive Taylor partial sum using exact arithmetic."""
    return sum(Q(x)**j/factorial(j) for j in range(2*x + 12))


def scalar_checks():
    def atan_bounds(x):
        terms = [(-1)**j*x**(2*j+1)/(2*j+1) for j in range(8)]
        return sum(terms), sum(terms[:-1])

    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    lo, hi = Q("3.14159"), Q("3.14160")
    assert lo < 16*a-4*d < 16*b-4*c < hi
    root2 = Q("1.415")
    assert root2**2 > 2
    assert Q(3, 4)-Q(9, 4)/25-Q(5, 2)/5 == Q(4, 25)
    assert 3*lo**2/64-3/(125*lo) > Q(".45")
    assert 500*hi < exp_lower(8)
    assert (2+root2)*(1+root2)+hi**2/2+hi**2*9/4 < 36
    assert 72/(125*lo) < Q(".45")**2
    assert (32/(9*hi))**2*(2-root2)/32 > Q(".023")

    # The exponential cut and the small angular errors.
    assert 448 < 144*lo
    assert Q("1e-96") + 2*hi/exp_lower(222) < Q("1e-95")
    h, delta, small = Q("1e-94"), Q("1e-44"), Q("1e-36")
    assert 4*hi/delta < exp_lower(105)
    assert hi**2/2+hi**2*106/4 < 300
    assert 4*(lo*delta/8)**2/(300+hi/2) > h
    assert 10*delta+24*delta/small < Q(".001")
    assert Q("1.001")/Q(".999") < Q("1.01")
    assert 4/small < exp_lower(85)
    assert 800*hi+2304*85 < 10**7
    assert Q("2.02")*h+2*10**7*delta**2 < Q("1e-80")
    r = Q("1e-34")
    assert 2*(4*hi*r*r+48*delta*r)+2*h < 100*r*r
    assert Q("1.01")*2*hi*(2*Q("1e-80")+Q("2.02e-95")) < Q("1e-38")**2

    # At most three mergers and a separating fan.
    assert (3*10**8)**3*r == Q("2.7e-9")
    assert Q("2.7e-9")*2*10**8 < 1
    d_min = 2*10**8*r
    b_min = d_min/10**8
    assert 8*hi+2*Q("1e-80")/b_min**2 < 26
    assert 4*hi*Q("1.01")*26 < 400
    assert 8*Q("1e-8")/(1-Q("1e-16")/2) < Q("9e-8")
    assert Q("9e-8")**100 < Q("1e-6")**101
    assert 1-(Q("5e-9")+hi/20)**2/2 > Q(".98")
    assert Q("1.005")**2*20/Q(".98") < 21
    assert Q("1e-13")**2 < d_min
    assert 1+hi*10**7/Q("1e-13") < exp_lower(60)
    assert 21*60 < 2000
    assert 2000*Q("1e-80")/Q("1e-13") < (d_min/100)**2
    assert Q(".9")+hi/200+Q(".01")+100*Q("1e-8") < 1
    assert Q(".18")**2*lo/Q("2.02")**2 > 4000*Q("1e-16")

    # Harmonic continuation and co-closed projection.
    z = Q(".0003")
    assert 4*((1-4*z)**(-2)-1) < Q(".01")
    assert 8*Q("1.01")*z < Q(".003")
    assert Q(".01")+3*Q(".003")*Q("1.01") < Q(".05")
    lam = Q(".01")
    assert 2*Q("1e-4")+2*Q("1e-6") < z
    assert (1+lam**2)/(1-lam**2)**2 < 4
    assert (1+Q("2.45"))**2 < 100*(1-lam**2) and Q("2.45")**2 > 6
    assert Q(".05")+Q("1.05")*10*lam+2*lam == Q(".175")
    assert Q(".175")/Q(".95") < Q(1, 2)
    print("Rational estimates for the area tests, heights, annuli and flux verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions when running these checks.")
    scalar_checks()
    check_words()
    check_presentations()
