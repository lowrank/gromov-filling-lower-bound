"""Algebra checks of the horizontal row, disk sign, ellipse and area.
Run with Python and SymPy. The analytic proof is in main.tex.
"""
import sympy as sp

def zero(e):
    assert sp.cancel(e) == 0, sp.factor(e)

r, eta, h0, h1, eps, k, kp, y, v, vb = sp.symbols(
    'r eta H Hbar eps k kp y v vbar'
)
I=sp.I
s=(eta-r**2)/(1-eta*r**2)
h=eta-r**2
T=1-r**4
c=2*r*(1+r**2)
B=c*k-T*kp
Q=1-2*r*(1+s)*h0/(1-r**2)-s*h0**2
zero(1-eta*((r+h0)/(1-r*h0))**2-(1-eta*r**2)*Q/(1-r*h0)**2)
zero(h*(r**2+1/s)-T)
zero(h-T*s/(1+r**2*s))
# Normalized stereographic differential at the moved point.
w,t,DH=sp.symbols('w t DH') # t denotes bar w
wp=(w+h0)/(1-t*h0)
dwp=(wp.diff(w)*(1+r**2)*v+wp.diff(t)*(1+r**2)*vb+wp.diff(h0)*DH).subs({w:r,t:r})
moved=(r+h0)/(1-r*h0)
moved_bar=(r+h1)/(1-r*h1)
zero(dwp/(1+moved*moved_bar)-(1-r*h1)/(1-r*h0)*(v+DH-r*(v-vb)*h0+h0**2*vb)/(1+h0*h1))
# Coefficient of the rotation in the horizontal connection.
dr=(1+r**2)*(v+vb)/2
dchi=(1+r**2)*(v-vb)/(2*I*r)
om=2*r**2/(1+r**2)+r*(1-r**2)*kp/((1+r**2)*k)
dz=eps*y*(kp*dr+I*k*om*dchi)
zero(dz-r*(v-vb)*eps*k*y-eps*kp*y*(v+r**2*vb))
zero(v+h*dz-c*eps*k*y*vb-r*(v-vb)*eps*k*y*h+h0**2*vb-
     (v-eps*B*y*vb+eps*kp*y*h*(v-vb/s)+h0**2*vb))
print("Horizontal formula passed")

x=sp.symbols('x')
D=(1-r**2)**2+4*r**2*x**2
Vabs2=(1-r**2)**2/D
Vreal=(1-r**2)*x*(4*x**2-3+r**2)/D
zero(1-Vabs2-4*r**2*x**2/D)
zero(1-Vabs2-sp.Rational(4,9)*r**2*Vreal**2-
     4*r**2*x**2*(9*D-(1-r**2)**2*(4*x**2-3+r**2)**2)/(9*D**2))
mu=4*r/(1+r**2)**2
zero(sp.diff(2*r**2/(1+r**2),r)-mu)
zero(c**2*mu-16*r**3)
zero(sp.diff(18*sp.sqrt(1+4*r**2/9),r)-8*r/sp.sqrt(1+4*r**2/9))
assert 6**2*13<22**2
print("Ellipse and limiting area passed")

# Standard moments check the sign and normalization in the disk lemma.
from functools import lru_cache
from math import factorial
tau=sp.symbols('tau')
@lru_cache(maxsize=None)
def circle(i,j):
    if min(i,j)<0 or i%2 or j%2:return sp.S.Zero
    return sp.Rational(factorial(i)*factorial(j),
                       2**(i+j)*factorial(i//2)*factorial(j//2)*factorial((i+j)//2))
def disk(i,j):
    return sp.Rational(2,max(1,i+j+2))*circle(i,j)
def average(i,j):
    return (1-tau)*circle(i,j)+tau*disk(i,j)
for a in range(6):
 for b in range(6-a):
  for c in range(6):
   for d in range(6-c):
    # f = y1^a y2^b, g = y1^c y2^d, R = (-y2,y1).
    i,j=a+c-1,b+d-1
    left=d*average(i+2,j)-c*average(i,j+2)
    if a*d==b*c:
        zero(left)
    else:
        zero(left-(a*d-b*c)*(disk(i,j)-tau*(disk(i+2,j)+disk(i,j+2)))/2)
print("Disk rotation and mixed-curl sign passed")

# Through test degree 2, every phase polynomial of total degree <=4
# is sampled exactly by the proposed 5+10+10 nodes.
gauss_radii=((1-1/sp.sqrt(3))/2,(1+1/sp.sqrt(3))/2)
for d in range(4):
    zero(sum(s**d for s in gauss_radii)/2-sp.Rational(1,d+1))
for m in range(2,30):
    n=2*m+1
    for mode in range(-2*m,2*m+1):
        assert (mode % n == 0) == (mode == 0)
        assert (mode % (2*n) == 0) == (mode == 0)
        assert (mode+n) % (2*n) != 0
print("Finite phase quadrature checks passed")
