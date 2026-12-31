"""Selected exact arithmetic for Short cuts and quadratic stability for circle fillings.

Only the Python 3 standard library is used. These tests check identities and
scalar margins. The geometric and analytic proofs are in the paper.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to enable assertions.")


def atan_sum(x, n):
    return sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(n))


def exp_lower(x):
    return sum(x**i/factorial(i) for i in range(17))


# Machin's identity with alternating bounds.
lo, hi = Q("3.1415"), Q("3.1416")
a, b = Q(1, 5), Q(1, 239)
assert lo < 16*atan_sum(a, 6) - 4*atan_sum(b, 5)
assert hi > 16*atan_sum(a, 7) - 4*atan_sum(b, 4)
assert exp_lower(Q("2.57")) > 13
assert exp_lower(Q("1.9")) > Q(20, 3)
assert exp_lower(Q(".59")) > Q(9, 5)


def grid():
    # These polynomials have degree at most two in each variable.
    # Equality on a 3 by 3 interpolation grid suffices.
    for s, t in product(range(-1, 2), repeat=2):
        d = (s-1)**2 + (t-1)**2
        assert 2*s*t + d == 1 + (s+t-1)**2
        assert 5*d - 4*s + 6*s*t == (2*s+2*t-3)**2 + (s-t-1)**2
    assert 64*hi+2 < 400
    assert Q(3, 2) + Q(25, 16) < lo
    for x in (Q(3, 4), Q(5, 4)):
        assert 12/x + 5*x < 20
        assert 8/x**2 + 1 < 16
    assert 2*(16+200/lo) < 400
    print("Grid costs, signed area, failure probability and caps passed.")


def mean(poly):
    # Mean over [0,pi] of a polynomial in z = sin(theta)^2.
    return sum(y*Q(comb(2*k, k), 4**k) for k, y in enumerate(poly))


def multiply(p, q):
    v = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            v[i+j] += x*y
    return v


def angular():
    c = Q(4, 3)
    cos2, cos4 = [1, -2], [1, -8, 8]
    w = [30, -204, 192]
    assert mean(w) == 0 and mean(multiply(w, w)) == 306
    # Columns are the means against 1, cos(2 theta), cos(4 theta), w.
    # Rows multiply |C|^2, <C,p>, |p_T|^2 and |p_N|^2 in E_b |Z|^2.
    rows = [
        ([Q(1, 2)], Q(1, 2), 0, 0, 0),
        ([0, c], Q(2, 3), -Q(1, 3), 0, -2),
        ([0, 0, c*c/2], Q(1, 3), -Q(2, 9), Q(1, 18), 0),
        ([0, c*c, -c*c], Q(2, 9), 0, -Q(1, 9), -Q(8, 3)),
    ]
    for p, *values in rows:
        assert [mean(multiply(p, q)) for q in ([1], cos2, cos4, w)] == values
    a = hi/12
    assert 32*(6+3*c*c*a*a) < Q("14.4")**2
    assert 32*c*c*a**4/10 < Q(1, 36)
    assert Q(".578")**2 > Q(1, 3)
    assert 4*306*Q("1.078")**2 < Q("37.8")**2
    assert 4*306 < (65-30)**2 and 24 < 65
    assert Q("14.4")+Q("37.8")+Q(65, 64) < Q(5, 6)*64

    def gain(x):
        return (1-4*x)/24 + (1-x)**2/8192

    assert gain(Q(".5004")**2) > Q(1, 600000)
    assert gain(Q(1, 4)) == Q(9, 131072) > Q(1, 15000)
    assert (1-4*Q(".1")**2)/24 == Q(1, 25)
    for n, target in [(600000, 480003200), (15000, 12003200),
                      (1200, 963200), (25, 23200)]:
        assert 400*(8+2*n) == target
    print("Second and fourth harmonics, angular loss and flux constants passed.")


def band():
    r = Q(1, 10)
    # -log(1-y) <= y/(1-y).
    k = Q(".0101")
    assert r**4/(1-r**2) < k**2
    assert k*Q("1.025") < Q(".0105")
    x = Q(".024")
    tail = x**2/2/(1-x/3)
    assert tail < Q(".0003") and 2*(x+tail) < Q(".05")
    assert Q(".0105")+tail < Q(".012")
    assert Q(".0105")+Q(".0123") < Q(".025")
    assert k*(1+Q(105, 95)) < 1
    assert r**2*(1+r**2)/(1-r**2)**2 < Q(".011")
    s, m = Q("1.5"), Q("1.3")
    assert Q(9, 2)*Q(".59")-1 < m*m
    assert Q(".0003")+Q(".025")*r**2 < Q(".005")*s*r
    bound = Q("1.03")**2*r**2*((s+m/s)**2+(Q("3.8")-1+(s*r)**2)/(1-r*r))
    assert bound < Q(".091")
    assert 1/Q("1.091")**2 > Q(".84")
    A, B, t = Q(".84")*Q(".989"), Q(".16")*Q(".011"), Q(".869")
    assert A-B-t*t > 0 and (A-B-t*t)**2 > 4*t*t*B
    assert (4*t*t-3)/24 > Q(1, 1200)
    assert 4*hi/101+Q(".001") < Q(".13")
    # log(1.1) >= .1-.1^2/2
    assert 2*Q(".13")/Q(".095") < lo
    assert Q(".59")**2*lo > Q(".13")*Q("2.02")**2
    assert 8*hi*1000+4 < 10**6
    print("Seam contraction, characteristic band and surgery margins passed.")


def several():
    x = Q(".0003")
    assert 4*((1-4*x)**(-2)-1) < Q(".01")
    assert Q("1.01")*8*x < Q(".003")
    assert Q(".01")+3*Q(".003")*Q("1.01") < Q(".05")
    v = Q("1e-4")
    assert (1+v**2)/(1-v**2)**2 < 4
    assert Q(".05")+Q("1.05")*10*v+2*v < Q(".06")
    assert Q(".06")/Q(".95") < Q(".1")
    assert 10+2*hi+Q("1e-20") < 18
    assert 8*hi+Q("1e-20") < 26
    assert 4*hi*26 < 19**2
    assert Q(18, 100)+8*hi+Q("1e-20") < 27
    # r_* <= r <= b/10 and b <= 10^-11 d.
    assert 2*hi*Q("1e-22")/1000 < Q(".001")**2
    assert 16*Q("1e-11") < Q("1e-8")
    assert 27*Q("1e-22") < Q(".18")**2*lo/Q("2.02")**2
    print("Several attachment estimates and coarea margins passed.")


def branches():
    s = Q("1.3")
    assert 1-(s/5)**2/2 > Q(".96")
    assert 32/Q(".96") < 36 and 4*hi < 16
    assert (2+hi)*s/5+10*s/20 < lo
    u, v = Q(1, 8), Q(4, 25)
    gap = Q("1.26")-2*hi*v
    assert gap > 0 and gap**2 > hi*(v+u)/(v-u)/400
    assert 40/lo < 13 and 4*Q("2.57")/lo < Q(10, 3)
    assert Q(80, 3)/400 < Q(".26")**2
    assert 1-(s/16)**2/2 > Q(".99")
    assert Q(".99")*Q(".28")/(128*hi) > Q(1, 1600)
    assert Q(1, 2)-s**2/24 > Q(61, 200)
    assert (Q(1, 2)**2+Q(3, 5)**2)/2 == Q(61, 200)
    assert 4*(2*hi/(s/20)**2+1) < 78**2
    assert 78-22*hi > 0 and (78-22*hi)**2 > 22*hi
    print("Odd loops, tilted semicircles and the genus-one constant 78 passed.")


def localization():
    assert 64*Q("1e-5")*100 < Q(3, 16)
    assert 1/hi-Q(".08") > Q(".2")
    assert 1/(4*hi) > Q("1e-5")
    r = Q(1, (2*10**13)**2)
    assert r < Q("1e-26")
    assert 100**2*Q("2e-16")*r < Q("1e-8")**2
    assert Q("2e-8")+2*hi*1000**2*Q("2e-16") < Q("1e-6")
    gamma = Q(1, 10**8*(4*10**13)**6)
    assert gamma > Q("2e-90")
    assert Q(45, 46)**2/78**2 - 1/(46**2*lo) > Q("6e-6")
    assert 78**2 < 45**2*lo
    assert 78**2*(1+1/lo) < 90**2
    assert 91**2 < 371200 == 16*23200
    print("Localization, cut threshold, length ratio and two-cut remainder passed.")


if __name__ == "__main__":
    grid()
    angular()
    band()
    several()
    branches()
    localization()
