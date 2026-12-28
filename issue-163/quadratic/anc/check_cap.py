"""Rational bounds on the zero in Section 6, using a positive series tail."""
from fractions import Fraction as F

def bounds(z, terms=200):
    s = 1-z*z
    v, d = F(7, 5), F(3, 2)
    a = d/2
    value = F(1)
    for n in range(1,terms+1):
        value -= a*s**n
        a *= (n*(n+v)-v*d/2)/((n+1)*(n+v))
    return value-a*s**(terms+1)/(1-s), value

left, right = F(39184253445,10**11), F(39184253446,10**11)
assert bounds(left)[1] < -F(3,10**12)
assert bounds(right)[0] > F(16,10**12)
print("Verified 0.39184253445 < c_* < 0.39184253446")
