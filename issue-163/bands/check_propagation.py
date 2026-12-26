"""Check the rational inequalities in the propagation estimate."""
from fractions import Fraction as F

def require(b):
    if not b:
        raise ArithmeticError("comparison failed")

r, c = F(1, 8), F(1, 200)
rows = [(0,5,186,9,37), (5,7,229,16,16), (7,9,277,27,229),
        (9,11,326,45,134), (11,12,352,56,9)]
for i,j,x,y,b in rows:
    k = F(j,36)
    m = (k*k+r*r-2*k*k*r*r)/(1-k*k*r*r)
    B = (k*k+r*r)/((1-k*k)*(1-r*r))
    phi, mup, mlow = F(y,1000), F(x,1000), max(r,F(i,36))
    require(mup**2 >= m and phi**2 >= B*(B-m))
    require(10*phi < 1-c)
    D = 10*mlow/(1+10*phi/(1-c))-1
    T = 10*mup/(1-10*phi/(1-c))-1
    h = F(9,100)*T+c
    require(0 < h < 1 and D-c-2*h/(2-h)> F(b,1000)>F(1,125))
require(F(11,6)**2*F(112,1000)+F(352,1000)*F(100,91) < F(4,5))
print("Verified the five cap estimates, reserve and wedge inequality")
