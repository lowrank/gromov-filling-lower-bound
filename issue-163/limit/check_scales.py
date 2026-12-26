"""Exact auxiliary arithmetic for the scaling limit (Python 3.10+)."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def atan(x, n):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


# Alternating sums in Machin's identity.
lo = 16*atan(F(1, 5), 12) - 4*atan(F(1, 239), 5)
hi = 16*atan(F(1, 5), 13) - 4*atan(F(1, 239), 4)
assert 3 < lo < hi < F(22, 7)

# Fixed degree bound. The first term equals one. For k >= 2 use
# the alternating expansion through -x^7/7!, with rational pi bounds.
def sin_lo(k):
    a, b = lo/(k+1), hi/(k+1)
    return a-b**3/6+a**5/120-b**7/5040


# Sum after N is bounded below by comparison with the integral of t^-2,
# since sin(pi/t) >= (pi/t)*(1 - pi^2 / (6*(N+2)^2)) for t >= N+2.
N = 128
partial = F(1)
for k in range(2, N+1):
    val = sin_lo(k)
    assert val > 0
    partial += val**2
tail = lo**2*(1-hi**2/(6*(N+2)**2))**2/(N+2)
assert 4*(partial+tail)/hi > F('5.50')
print("Fixed degree energy strictly exceeds 5.50.")

# Check finite estimates for 0 < s <= 0.01. Put v=s^(1/4) and d=b/sqrt(s).
v, d = F(8, 25), F(613, 1000)
assert v**4 >= F(1, 100) and d*d >= F(3, 8)
assert F(3, 8)*F(1, 100) < F(1, 16)**2
invsq = F(8, 3)*v**2   # upper bound for (bn)^-2
moment = 1-hi**2/2*F(9, 16)**2*invsq
assert F(15, 16)*(1-F(9, 8)**2/6)*moment >= F(1, 4)
residual = (2*hi**2 + 2*hi*(v/8 + hi**4/16*v**3)
            + 2*d*v**3 + 32*d*(1+v**3)/lo**2)
assert residual < 30
assert F(3265, 1000)**2 < F(32, 3) < F(3266, 1000)**2
print("Finite remainder at most 30 s^(3/4). Leading constant in (3.265,3.266).")
