"""Symbolic checks for the coefficients on long cylinders. Requires SymPy."""
import sympy as s

v, t, r = s.symbols("v t r", positive=True)
pi = s.pi

# Round Green convolution and the derivative of A.
f = pi/2-t
assert s.trigsimp(-s.diff(s.sin(t)*s.diff(f,t),t)/s.sin(t)-s.cot(t)) == 0
H = s.integrate((pi/2-v)*s.sin(v), (v,0,t))
assert s.simplify(H-(pi/2-(pi/2-t)*s.cos(t)-s.sin(t))) == 0
Ap = 2*H/s.sin(t)
assert s.trigsimp(Ap.subs(t,pi-t)-Ap) == 0
assert s.limit(Ap/t,t,0) == pi/2
assert s.simplify(s.diff(pi*t*s.sin(t)/4-H,t)
                  -t*s.sin(t)+pi*(s.sin(t)-t*s.cos(t))/4) == 0

# Trace energy for one cylinder Fourier mode on the two parity subspaces.
n, T = s.symbols("n T", positive=True)
for parity, fun, ratio in [(1,s.cosh,s.tanh),(-1,s.sinh,s.coth)]:
    u = fun(n*(t-T/2))/fun(n*T/2)
    assert s.simplify(u.subs(t,0)-parity) == 0
    assert s.simplify(s.diff(u,t,2)-n**2*u) == 0
    assert s.trigsimp(s.diff(u,t).subs(t,T)/n-ratio(n*T/2)) == 0

# The logarithmic terms cancel in T'+M.
L, a, G = s.symbols("L a G", positive=True)
assert s.expand_log(a*L+2*s.log(r)+2*s.log(1/r)-2*G,force=True)==a*L-2*G

# First order comparisons for one pair. The variable x denotes 1/L.
x, d, A, B = s.symbols("x d A B")
C = 2*pi*(1+x*d*d/a)
I = pi/2-x*A/a
Jupper = (pi**3 - 4*pi**2*x*A/a + 4*pi*x*B**2/a)/(2*pi**2)
Jlower = (2*pi**2 + 4*pi*x*(d*B-A)/a)**2 / (4*pi**2*C)
def first(expr):
    return s.simplify(s.diff(expr,x).subs(x,0))
assert first(pi**2/I)==4*A/a
assert s.simplify(first(I-Jupper)-(A-2*B**2/pi)/a)==0
assert s.simplify(first(Jlower-pi**2/C)-2*(d*B-A)/a)==0
assert s.simplify(first(Jupper-Jlower)-(pi*d-2*B)**2/(2*pi*a))==0
print("Spherical identities, cylinder trace modes and first order area coefficients passed")
# Cylinder pole coefficient, activity test and the limiting atom.
import sympy as s
v,u,x,B,d,z=s.symbols("v u x B d z",real=True)
pi = s.pi
assert s.simplify(s.integrate(1-u,(v,0,u))+s.integrate(u,(v,u,1))-2*u*(1-u)) == 0
assert s.simplify((1-z**2)*s.diff(s.log(1+z),z,2)-2*z*s.diff(s.log(1+z),z)+1) == 0
assert s.limit(2*s.log(1+s.sin(d/2))/d,d,0)==1
assert s.simplify((1-(1-2*u)**2)/4-u*(1-u))==0
assert s.simplify(s.diff(s.sqrt(1+2*x*z+z**2),z).subs(z,0)-x)==0
assert s.simplify(s.integrate((1-x**2)*s.exp(-v)/4,(v,0,s.oo))-(1-x**2)/4)==0
M=pi**2/2-B
assert s.simplify((2/pi)*(B+M)**2-2*pi*M-(2*pi*B-pi**3/2))==0
print("Longitudinal kernel, spherical mean, Parseval bound and limiting atom passed")


# The dual one-variable calculation and the constant in Corollary 8.3.
from fractions import Fraction as Q
from math import factorial
s0,t0 = s.symbols('s0 t0',real=True)
u0 = (1-s0)/2
for n0 in range(6):
    # Integration against a symmetric polynomial f(v)=(1-2v)**(2n).
    poly=(1-2*v)**(2*n0)
    pair = 2*((1-u0)*s.integrate(poly,(v,0,u0))
              + u0*s.integrate(poly,(v,u0,1)))
    expected=s.integrate(t0**(2*n0),(t0,0,1))-s0*s.integrate(t0**(2*n0),(t0,0,s0))
    assert s.simplify(pair-expected)==0
pi_upper = Q(22,7)
exp_lower = sum(Q(20**i, factorial(i)) for i in range(32))
assert exp_lower > 10**8
delta = Q(1,8)
assert 16*pi_upper**2*4*delta*4/exp_lower < 2*delta**2
assert 2*delta+(2+4*pi_upper)*4/exp_lower < Q(1,2)
assert 4*(Q(3,40)+4*pi_upper*72) < 4000
assert 16*3*40/exp_lower < Q(1,8000)
print("Envelope normalization and finite cylinder constants passed")
