"""Symbolic normalizations for the band examples and period selection."""
import sympy as s

pi = s.pi
u,v,h,r,z,b,n = s.symbols("u v h r z b n",positive=True)
# On a rim the squared derivative of 2 asin(r sin(v/2)) is below r**2.
d = 2*s.asin(r*s.sin(v/2))
gap = r**2 - s.diff(d,v)**2
target = r**2*(1-r**2)*s.sin(v/2)**2/(1-r**2*s.sin(v/2)**2)
assert s.trigsimp(gap-target) == 0

# The inclination law integrates to one. Then transform the mixture
# at fixed height by b**2 = z**2 + u*(h**2-z**2).
assert s.simplify(s.diff(-s.sqrt(h**2-b**2)/h,b)
                  -b/(h*s.sqrt(h**2-b**2))) == 0
x = z**2+u*(h**2-z**2)
assert s.cancel((s.diff(x,u)/(2*pi*h))**2/((h**2-x)*(x-z**2))
                - 1/(4*pi**2*h**2*u*(1-u))) == 0
assert s.integrate(1/s.sqrt(u*(1-u)),(u,0,1)) == pi

# Surface area and normalizations for the normalized Green objective.
C = 2*pi*n*h
assert s.simplify(pi**2/C-pi/(2*n*h)) == 0
assert s.simplify((2*pi)**2*pi**2/(2*C)-2*pi**4/C) == 0

# Moving both endpoints and applying oddness adds twice the primitive.
left,right,start,period=s.symbols("left right start period")
primitive=s.Function("primitive")
Dprimitive=lambda t: -primitive(t)
def translated(y):
    return Dprimitive(start)-Dprimitive(y)+period+primitive(y)-primitive(start)
assert s.expand(translated(right)-translated(left)
                -2*(primitive(right)-primitive(left))) == 0
print("Band distances, inclination mixture, area and period translation passed")
