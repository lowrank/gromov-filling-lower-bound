"""Exact scalar checks for channels.tex.

Every bound is checked after taking the largest allowed n-dependent
factor at n=1. These checks do not replace the geometric proof.
"""
from fractions import Fraction as F
from math import gcd

ONE = F(1)
PI_LOW, PI_UP = F(314, 100), F(22, 7)
RADIUS = F(1, 10)
H, RHO, GAP = F(1, 50), F(2, 125), F(1, 100)
# arcsin(t)/t <= (1-t^2)^(-1/2) < 1.01 for 0<t<=0.1
U = F(101, 100)
assert U**2 * (ONE - RADIUS**2) > ONE
# Area surplus divided by r^2
assert ((1 + U + 2*H) * PI_UP + 64*(H + GAP)**2 / PI_LOW) < F("6.5")
E = 2*RHO + GAP**2 / 8
assert 2*H > E
assert E < F("0.032013")
assert 2*E*(2+E) < F("0.362")**2 < (PI_LOW/8)**2
assert (H*RHO)**2 < F("0.00033")**2 * (1-RHO**2)
# Annulus Hessian
assert (U**2 + F(1, 4))**3 * F("0.69")**2 < 1
assert (1-RADIUS**2)*F(7,8) > F("0.86")
assert 1/F("0.69") + 1/F("0.86") < 3
assert min(F(1,3), 1/(3*H)) > 4*RHO
# Jump estimates
delta = max(F("0.362")+3*RHO, GAP+6*RHO) + 2*(F("0.00033")+U*RHO)
assert delta < F("0.45")
assert 4*(1 - F("0.45")**2 / 2 - F("0.45")) > F("1.7")
assert F("1.6") * PI_LOW * RHO**2 > F(7, 6000)
# Smaller patch after cancelling z = epsilon/n, using z<=1
small = F(1, 4000)
gap = F(1, 200)
tiny_E = 2*small + gap**2/8
assert tiny_E < F("0.000504")
assert 2*tiny_E*(2+tiny_E) < F("0.045")**2
assert U*H < F("0.021")
delta = max(F("0.045")+3*small, gap+6*small) + 2*(F("0.021")+U)*small
assert delta < F("0.047")
assert 4*(delta+delta**2/2) < F(1,4)
assert F("0.05") - F("0.045") - (F("0.021")+2*U)*small > F("0.004") > gap/2
assert (3+F("0.021")+U)*small < F("0.0011")
assert small*(2*U+(3+H)*U**3) < F(1,10)
assert 8*F("0.104") < 1
assert PI_LOW * small**2 > F(7, 4*10**7)
# Finite sanity checks on both rotations in addition to the gcd proof
for n in range(1, 101):
    size, step = 8*n, 2*n + 1
    assert gcd(step, size) == 1
    perm = {i:(i+step-1) % size for i in range(size)}
    seen = set()
    for i in range(size):
        if i not in seen:
            j = i
            for _ in range(4):
                assert j not in seen
                seen.add(j)
                j = perm[j]
            assert j == i
    assert len(seen) == size
print("All rational estimates and sample rotation checks passed.")
