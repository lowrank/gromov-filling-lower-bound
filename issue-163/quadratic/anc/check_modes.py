"""Check the exact arithmetic in Section 5 independently."""
from fractions import Fraction as F
coeff = [F(1), F(3,4), F(1,2), F(1,4), F(0)]
left = F(0)
for j in range(4):
    cp, cq = coeff[j:j+2]
    E = F(2*j+3,4)*cp-F(j+1,2)*cq
    N = F(j+3,2)*cp-F(2*j+5,4)*cq
    left += F(2,(j+1)*(j+2))*E*E+F(2,(j+2)*(j+3))*N*N
assert left == F(2047,3840) < F(9,16)
assert F(9,16)-left == F(113,3840)
print('Energy difference over four pi:', F(9,16)-left)
