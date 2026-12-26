"""Exact auxiliary arithmetic for the quantitative phase estimate (Python 3.10+)."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def atan(x, n):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


# Alternating sums in Machin's identity.
lo = 16*atan(F(1, 5), 12) - 4*atan(F(1, 239), 5)
hi = 16*atan(F(1, 5), 13) - 4*atan(F(1, 239), 4)
assert 3 < lo < hi < F(22, 7)

assert F(4, 1)/lo < F(4, 3)
# Coefficients of (1+x)(1-7x/3) - (1-5x)(1+5x/3)^2.
a, b = F(7, 3), F(5, 3)
assert (1-a+5-2*b, -a+10*b-b*b, 5*b*b) == (F(1, 3), F(104, 9), F(125, 9))
assert 4+F(4, 15) <= F(13, 3)
assert 8+F(208, 9) < 32 and F(8, 5)*64 < 104
assert (4*24*hi*2*104)**2 < 3*192**4
assert 2*8+2*4*36*2 == 592 and 192**2*592 < 4700**2
assert 4*hi+4/lo < 14 and 2*4700**4 < 5600**4
assert 5600**4 < (205-140)**4*8**9 and 64*hi < 205
print("Auxiliary coefficient and exponent checks passed.")


def check(n, lower, necessary):
    y = [(2*i+1-n)**2 for i in range(n)]
    w = [isqrt((n*n-k)*(20*n*n-9*k)**2) for k in y]
    h = [sum(w[i]*w[i+l] for i in range(n-l)) for l in range(n+1)]
    kappa = [F(h[l]+h[l+1], 2*h[0]) for l in range(n)]
    assert kappa[0] > 0
    bound = 16/hi*sum((v/(2*l+1))**2 for l, v in enumerate(kappa))
    assert bound > F(lower)
    diff = F(lower) - F("6.22441")
    assert diff > 0 and diff**4 > 4700**4*n**9*F(necessary)**2
    print(f"n = {n}: C > {lower}, e_n > {necessary} if A <= 6.22441.")


check(128, "6.230516", "5.5e-22")
check(160, "6.241172", "1.5e-21")
check(256, "6.257047", "7.0e-22")
check(512, "6.270170", "6.0e-23")
