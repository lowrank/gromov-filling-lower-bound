"""Rational checks of the scalar inequalities in collar.tex."""
from fractions import Fraction as F
P, Q = F(314159, 100000), F(314160, 100000)  # lower and upper bounds for pi
B = F(3, 2)
s2 = B**6 / (4*P**2 - B**4)
q = B**2 + s2
assert s2 < F('.34') and q < F('2.59')
assert B**2 * q / (4*P) < F('.47')
assert F('.53') * 4 / (Q * F('3.75')) > F(1, 6)
assert Q**2 / 4 - 1 < (B-1)*(3*B+1)
assert 1+q < 4
assert F(1, 6*16) > F(1, 100)
assert Q/100 < F(1, 3)
assert 2*q + 4*(s2 + (B-1)**2) < 8
assert F(9, 128)*B*(4+1+F(3, 8)) < F(3, 5)
assert 4*F('.3')+3*F('.3')**2 < 2
assert F(9, 128)*F('1.3')*4 < F(3, 8)
assert F('.293')**2 < F(3, 8)*(1 - 1/F('1.3'))
assert F('.293')**2 + F(36, 25)*(Q**2/8-1-F(1, 9)) < F(4, 15)
assert 2*(2-2/P)**2-1 > 1/F('.61')**2
assert Q < 4
assert 2*(Q-1)**2 < P**2
assert (1+Q**2/4)**3 < P**2 * F(9,4)**2
print('All scalar checks passed.')
