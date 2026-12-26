"""Exact auxiliary arithmetic for the coupled multiplier estimate (Python 3.10+)."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def atan(x, n):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


# Alternating sums in Machin's identity.
lo = 16*atan(F(1, 5), 12) - 4*atan(F(1, 239), 5)
hi = 16*atan(F(1, 5), 13) - 4*atan(F(1, 239), 4)
assert 3 < lo < hi < F(22, 7)

lam = F(29, 40)
assert F(73, 48) < F(837, 500)
assert F(837, 500)**2 < 4*lam**2*F(4, 3)


def multiply(p, q):
    ans = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            ans[i+j] += a*b
    return ans


# Upper Taylor polynomial for (sinc sqrt(y))^2 through y^6.
p = [F((-1)**k*2**(2*k+1), factorial(2*k+2)) for k in range(7)]
# Difference 837/500 - [25/48 + (y-1/3) p + (4/3) p^2].
diff = [-F(4, 3)*a for a in multiply(p, p)]
diff[0] += F(837, 500) - F(25, 48)
for i, a in enumerate(multiply(p, [-F(1, 3), F(1)])):
    diff[i] -= a
d = len(diff)-1
assert d == 12


def bernstein(a, step):
    power = [sum(diff[k]*comb(k, j)*a**(k-j) for k in range(j, d+1))*step**j
             for j in range(d+1)]
    return [sum(power[j]*F(comb(i, j), comb(d, j)) for j in range(i+1))
            for i in range(d+1)]


for i in range(64):
    assert min(bernstein(F(i, 16), F(1, 16))) > 0
print("Coupled spectral envelope on 64 intervals and analytic tail passed.")

assert 32*lam/3 < F('2.781')**2 and 12/(lo*lam)-1 < F('4.269')
assert 12/(hi*lam)-1 > 4 and 2*hi < 32*lam/3
s = F('.000419')
assert 2*lo-F('6.22441')-F('4.269')*s > 0
assert (2*lo-F('6.22441')-F('4.269')*s)**2 > F('2.781')**2*s
print("Single box bound requires s > 0.000419 if A <= 6.22441.")

n = 256
y = [(2*i+1-n)**2 for i in range(n)]
w = [isqrt((n*n-k)*(20*n*n-9*k)**2) for k in y]
h = [sum(w[i]*w[i+l] for i in range(n-l)) for l in range(n+1)]
r = [F(h[l]+h[l+1], 2*h[0])**2 for l in range(n)]
b, q, L = F('131.75'), F('.593'), F('78.11')
for l, v in enumerate(r + [F(0)]):
    assert (2*l+1)**2*v+b*b*(v+(v-q)**2) <= 2*b*L
action = 16/hi*sum(v/(2*l+1)**2 for l, v in enumerate(r))
assert action-32/(lo*L*L) > F('6.25537')
assert F('6.25537')-(L-1)*F('.000401') > F('6.22441')
print("256-mode spectral test passed. A > 6.25537 - 77.11 s_256.")
