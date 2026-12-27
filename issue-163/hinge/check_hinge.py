#!/usr/bin/env python3
"""Exact algebra for One-sided tests and crossing angles.
Python 3 with SymPy 1.13.3. Geometry and limits are in the paper.
"""
import sympy as s

if not __debug__:
    raise SystemExit("Run without -O")


def zero(expr):
    assert s.cancel(s.expand(expr)) == 0, expr


n, b, x, t = s.symbols("n b x t", real=True)
sn, cn, sb, cb = s.symbols("s_n c_n s_b c_b")
# Integrate the product of cosines by the sum and difference formula.
prod = (sn*cb-cn*sb)/(2*(n-1)) + (sn*cb+cn*sb)/(2*(n+1)) - cb*sn/n
coeff = (cb*sn-n*sb*cn)/(n*(n**2-1))
zero(prod-coeff)
a = s.symbols("a", real=True)
assert s.trigsimp(s.cos(2*a-b)-s.cos(b)-2*s.sin(a)*s.sin(b-a)) == 0
assert s.trigsimp(s.cos(2*a+b)-s.cos(b)+2*s.sin(a)*s.sin(b+a)) == 0
U = (s.sin(b)-b*s.cos(b))/2
assert s.trigsimp(s.integrate(s.sin(a)*s.sin(b-a), (a, 0, b))-U) == 0
print("Positive-part identity and Fourier coefficients OK")

# Evaluate the weighted multipliers in all six congruence classes.
mult = -(4*n**2-1)*cn*coeff/2
root = s.sqrt(3)
table = [(4*n*n-1)/(4*(n*n-1)), (4*n*n-1)/(16*n*(n+1)),
         (4*n*n-1)/(16*n*(n-1))]
for j in range(6):
    val = mult.subs({cn: s.cos(j*s.pi/3), sn: s.sin(j*s.pi/3),
                     cb: s.Rational(1, 2), sb: root/2})
    zero(val-root*table[j % 3])
# A numerator evaluated at n=2+x with positive constant and
# nonnegative other coefficients is positive on the whole half-line.
for fn, sign in zip(table, (-1, 1, -1)):
    num, den = s.fraction(s.cancel(sign*s.diff(fn, n)))
    for p in (num, den):
        q = s.Poly(p.subs(n, 2+x), x)
        assert q.TC() > 0 and all(v >= 0 for v in q.all_coeffs())
low = s.Rational(63, 320)
high = s.Rational(35, 32)
assert table[1].subs(n, 4) == low < s.Rational(1, 4)
assert table[0].subs(n, 3) == high > 1
assert s.Rational(1, 4) < table[2].subs(n, 2) == s.Rational(15, 32) < 1
assert 2*(s.Rational(1, 4)-low) < s.Rational(3, 12)
print("All residue classes, monotonicity and sharp endpoints OK")

# Remaining aperture tests. Use pi<22/7 and sin y <= y for y>=0.
expr = mult.subs({n: 2, cn: cb**2-sb**2, sn: 2*sb*cb})
zero(expr+s.Rational(5, 2)*sb**3*(cb**2-sb**2))
p = s.Rational(22, 7)
assert p**2/98 < (1-p/4)/2
assert 1-2/s.sqrt(5) < s.Rational(1, 9)
assert s.simplify(s.tan(s.pi/10)**2-(1-2/s.sqrt(5))) == 0
assert p**2/50 < (1-2*p/15)/2
print("Small cutoffs and rational denominator bounds OK")

# Cost of the patch with x=|cos(theta)|.
stretch = 1+t/2
zero(1+t*(2*x**2-s.Rational(3, 2))-stretch*x
     -(1-x)*(1+t/2-2*t*(1+x)))
zero(x*x/2-(2*x*x-s.Rational(3, 2))-s.Rational(3, 2)*(1-x*x))
assert (1+t/2-4*t).subs(t, s.Rational(2, 7)) == 0
assert s.Rational(2, 3) - s.Rational(1, 3) < s.Rational(1, 2)
print("Flat patch lower and upper comparisons OK")
