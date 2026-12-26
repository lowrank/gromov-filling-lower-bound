"""Exact auxiliary arithmetic for the reflection comparison (Python 3.10+)."""
from fractions import Fraction as F


def atan(x, n):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


# Alternating sums in Machin's identity.
lo = 16*atan(F(1, 5), 12) - 4*atan(F(1, 239), 5)
hi = 16*atan(F(1, 5), 13) - 4*atan(F(1, 239), 4)
assert 3 < lo < hi < F(22, 7)


def absolute_moment(j):
    """Integral of |x|^j (2-|x|)/4 on [-2,2]."""
    return F(2**(j+1), (j+1)*(j+2))


m1, m2, m3 = (absolute_moment(j) for j in range(1, 4))
assert (m1, m2, m3) == (F(2, 3), F(2, 3), F(4, 5))
q = F(2, 3)
c = 4*(m1 + q*q*m2/2 - q**3*m3/12)
assert c == F(1288, 405)
assert (1+q)*F(3, 10) == F(1, 2)
assert 2/(lo*q) < 1
assert c*((3*lo/10)**2 + 2*3*lo/10) > 2*hi
assert 4*c < F('3.57')**2
gap = 2*lo - F('6.22441')
assert gap > 0 and gap**2 > 4*c*F('.000271')
assert F(4, 16)**2 + F(16, 32)**2 < 1
for n in range(3, 129):
    # Sum of the odd frequencies and cancellation at pi/n by pairing
    # j with 2n-j, plus an exact test on the example's lower bound.
    modes = list(range(1, 2*n, 2))
    assert sum(modes) == n*n and modes == [2*n-j for j in reversed(modes)]
    if n >= 9:
        assert 2*(n-2)**2 > hi**2*n
print("Reflection comparison: scalar estimates and frequency checks passed.")

from math import isqrt


def phase_bounds(n, action, penalty):
    y = [(2*i+1-n)**2 for i in range(n)]
    w = [isqrt((n*n-k)*(20*n*n-9*k)**2) for k in y]
    h = [sum(w[i]*w[i+l] for i in range(n-l)) for l in range(n+1)]
    kappa = [F(h[l]+h[l+1], 2*h[0]) for l in range(n)]
    assert kappa[0] > 0
    L = max((2*l+1)*v for l, v in enumerate(kappa))
    C = 16/hi*sum((v/(2*l+1))**2 for l, v in enumerate(kappa))
    D = L + 8*n/(lo*lo*L)-1
    assert C > F(action) and D < penalty
    print(f"First {n} odd modes: action > {action}, penalty < {penalty}.")


phase_bounds(128, '6.230516', 57)
phase_bounds(160, '6.241172', 71)
phase_bounds(256, '6.257047', 113)
phase_bounds(512, '6.270170', 225)
assert F('6.257047')-113*F('.000288') > F('6.22441')
