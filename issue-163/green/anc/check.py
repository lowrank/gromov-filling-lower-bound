"""Symbolic checks of the normalizations and first variation. Requires SymPy."""
import sympy as s

t, r = s.symbols("t r", positive=True)
G = -s.log(s.tan(t/2))
# With t in (0, pi), cosh(-log tan(t/2)) is the half-sum below.
K = (s.tan(t/2) + 1/s.tan(t/2))/2
assert s.trigsimp(s.diff(G, t)*s.sin(t)+1) == 0
assert s.trigsimp((K*s.sin(t)).rewrite(s.sin).expand(trig=True)-1) == 0
sphere = 2*s.pi*s.integrate(1, (t, 0, s.pi))
assert sphere == 2*s.pi**2
I = sphere/(4*s.pi)
assert I == s.pi/2
assert 4*s.pi*I**2 == s.pi**3
assert s.pi**2/I == 2*s.pi

# Weighted variance for the polar scale factors.
a = s.symbols("a:5")
b = s.symbols("b:5")
mean = sum(u*v for u,v in zip(a,b))
second = sum(u*v*v for u,v in zip(a,b))
double = sum(u*v*(b[i]-b[j])**2 for i,u in enumerate(a) for j,v in enumerate(a))
assert s.expand(sum(a)*second-mean**2-double/2) == 0

# Angular divergence of a radial measure under a holomorphic vector field.
n = s.symbols("n", positive=True, integer=True)
m = s.Function("m")(r)
f = m*r**n*s.exp(s.I*n*t)
dw = s.exp(-s.I*t)*(s.diff(f,r)-s.I*s.diff(f,t)/r)/2
coeff = s.simplify(dw*s.exp(-s.I*(n-1)*t))
assert s.simplify(coeff-r**(n-1)*(n*m+r*s.diff(m,r)/2)) == 0
assert s.simplify(2*r**n*coeff-s.diff(r**(2*n)*m,r)) == 0

# A quadratic polynomial intertwining w -> xi*w forces xi=1 if a0!=0.
w, xi = s.symbols("w xi")
P = sum(a[i]*w**i for i in range(3))
assert s.expand((P.subs(w,xi*w)-xi*P).subs(w,0)-a[0]*(1-xi)) == 0

# Concavity with a square remainder and optimization in the step size.
x,y,B,L = s.symbols("x y B L", positive=True)
assert s.simplify(x+(y**2-x**2)/(2*x)-y-(y-x)**2/(2*x)) == 0
assert s.simplify((2*t*L+t**2*B).subs(t,-L/B)+L**2/B) == 0
print("Round normalization, variance, angular divergence, monodromy and gain passed")
