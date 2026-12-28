"""Exact checks of scalar claims in main.tex, using rational arithmetic only.

This verifies polynomial identities, signs and thresholds.
The geometric and analytic arguments are given in the manuscript.
"""
from fractions import Fraction as Q


def atan(y):
    n = 16
    s = sum((-1)**j*y**(2*j+1)/(2*j+1) for j in range(n))
    return s, s+y**(2*n+1)/(2*n+1)


a, b = atan(Q(1, 5))
c, d = atan(Q(1, 239))
p, P = Q("3.14159"), Q("3.14160")
assert p < 16*a-4*d < 16*b-4*c < P
B = Q(".292163")
assert 4/p-1 < 1-4/p*(6-p)/(2+p) < 1-4/P*(6-P)/(2+P) < B
assert 4/(p*(1-B)) < 2
assert 9/(p**2*(1-B**2)) < Q(".997")
assert (4/P)**3 > 2
assert Q(3,4)*(198+64)*2 < 400
print("Pi, distortion and auxiliary estimates passed")


def cubic_terms(y, z):
    # Positive powers with positive coefficients use y, negative terms use z.
    return (
        4*y**3 + 36*y**2 - 96*z - 240,
        9*y**3 + 42*y**2 - 36*z - 360,
        2*y**3 + 52*y**2 - 72*z - 144,
        y**3 - 2*z**2 + 12*y - 24,
    )


def horner(coefs, x):
    v = Q(0)
    for a in reversed(coefs):
        v = x*v+a
    return v


# After multiplication by (2+pi)^2, each derivative factorization
# is a polynomial of degree at most 3 in pi and at most 6 in v.
# Equality at the grid below proves both identities.
for pi in map(Q, range(1, 5)):
    L = (6-pi)/(2+pi)
    left = (4*pi-12, 9*pi-30, 2*pi-20, pi-2)
    right = cubic_terms(pi, pi)
    for v in map(Q, range(7)):
        for num, den, factored in (
            ((3, 1), (2, 1, 1), (1-v**2)*horner(left, v)),
            ((3-L, 4+2*L, 1-L), (1+L, 4-2*L, 3+L),
             4*v*(1-v**2)/(2+pi)**2*horner(right, v)),
        ):
            N, D = horner(num, v), horner(den, v)
            n = horner([i*a for i,a in enumerate(num) if i], v)
            h = horner([i*a for i,a in enumerate(den) if i], v)
            deriv = pi*(1-v)*(D*D+v*N*N)-2*(1+v)**2*(D*(N+2*v*n)-2*v*N*h)
            assert deriv == factored
assert 4*p-12>0 and 9*P-30<0
assert 2*(2*P-20)+3*(P-2)<0 and 16*P-64<0
assert cubic_terms(P,p)[0]<0 and min(cubic_terms(p,P)[1:])>0
assert sum(cubic_terms(p,P))>0
print("Derivative factorizations and signs passed")


# Section 5. Separate the conformal and conjugate linear components.
assert 1/(1-B)**2 < 2 and B**2/(1-B**2) < Q("0.1")
r, s = Q(1,125), Q(3,40)
tau, p1, q1 = r+2*s, r+s, 5*s/3
assert 0 < tau < 1
h3 = (2*s-4*r)/3-q1**2-Q(1,49)
h5 = r-p1**2/(1+tau)
assert 0 < h3 <= Q(".004") and 0 < h5 <= Q(".003")
assert 2*q1**2 <= 10*h3 and 2*p1**2/(1-tau**2) <= 10*h5
assert B < Q(".293")
assert (2+Q(".004"))*Q(".293")**2+Q(".003")/4 < Q(".173") < Q(2,11)
assert 5+17*Q("49.1") <= 840
assert 1-Q(".02")*Q("49.1") >= Q(1,60)
print("Separate squares and distortion estimates passed")

# Section 6. Density identities reduced to scalar polynomials.
# After writing w = sqrt(4/3+t^2 c^2), the identities follow by
# w^2=4/3+t^2 c^2 and c(w+t^2 c)=1/3, respectively.
for c in map(Q, range(3)):
    for t in map(Q, range(3)):
        for w in map(Q, range(3)):
            d = c+w
            assert -(1-t*t)*c*c-d*d+2*d*c == t*t*c*c-w*w
            assert -(1-t*t)*c*c+d*c == c*(w+t*t*c)
assert Q(1,4)+Q(4,9)<1
print("Local data comparisons passed")

# Section 7. Scalar bounds after the second moment identity.
assert 1/(1-B**2)<Q("1.1")
assert 4/(p*(1-B))<Q("1.8")
assert (Q(4,3)+2+Q(4,11)*Q("2.2"))*Q(3,2)==Q("6.2")
assert Q("6.2")+Q(".275")<Q("2.55")**2
assert Q("1.415")**2>2
assert Q("1.1")*Q(9,4)*(Q("1.8")*Q("1.415")+Q("1.1")*Q("2.55"))**2<72
print("Height moment checks passed")
