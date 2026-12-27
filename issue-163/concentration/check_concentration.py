#!/usr/bin/env python3
"""Exact scalar checks for A uniform angular gap in the filling problem for the circle.

Tested with Python 3 and SymPy 1.13.3. The geometric claims and limit
arguments are proved in the manuscript. No numerical value of the
existential gap constants is assumed or computed.
"""
import math
import sympy as s
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assert.")


def equal(lhs, rhs):
    residual = s.factor(s.together(lhs - rhs))
    assert residual == 0, residual


def loop():
    u, v, w, r, t, q = s.symbols("u v w r t q", real=True)
    # Check L directly for a basis of polynomial tests, including its
    # tangent intercept and the sign-controlling second derivative.
    for n in range(13):
        integral = s.integrate(n*(u*u+w*w)**(n-1), (w, 0, v)) if n else 0
        result = (u*u+v*v)**n - 2*v*integral
        equal(result-v*s.diff(result, v), (u*u+v*v)**n)
        equal(s.diff(result, v, 2), -2*n*(u*u+v*v)**(n-1) if n else 0)
        equal(result, sum(Q(math.comb(n, j), 1-2*j)*u**(2*(n-j))*v**(2*j)
                          for j in range(n+1)))
    primitive = r/(1-r*r)+s.atanh(r)
    equal(s.diff(primitive, r), 2/(1-r*r)**2)
    equal((1/(1-r*r)-r*primitive)/q, (1-r*s.atanh(r))/q)
    # The rational test minus its linear part is increasing on [0,1].
    equal(s.diff(1/(1-t*w)-t*w, w), t*t*w*(2-t*w)/(1-t*w)**2)
    print("Loop integrand, powers 0 through 12, rational family and linear remainder OK.")



def angular():
    j = s.symbols("j", integer=True, positive=True)
    # Negative coefficients of sqrt(1-x) in degrees j>=1.
    # Check the first coefficient and the exact ratio at all j.
    equal(Q(math.comb(2, 1), 4), Q(1, 2))
    equal((2*j+2)*(2*j+1)/(4*(j+1)**2)*(2*j-1)/(2*j+1),
          (j-Q(1, 2))/(j+1))
    # The binomial Fourier coefficients of cos^(2n) sum to one.
    for n in range(1, 513):
        row = [math.comb(2*n, n)]
        for i in range(n):
            val, rem = divmod(row[-1]*(n-i), n+i+1)
            assert rem == 0
            row.append(val)
        assert row[0]+2*sum(row[1:]) == 4**n
    x, G, t = s.symbols("x G t", positive=True)
    q = 1-t*x
    equal((1-t*G/q)/q**2, (1-t*(x+G))/q**3)
    equal(t*(1-x-G)/2-t*(x-G/2), t*(1-3*x)/2)
    equal(2/(4*j*j-1), 1/(2*j-1)-1/(2*j+1))
    print("Angular series recurrence, 512 Fourier rows and gradient cancellation OK.")



def density():
    a, b, c, p, q, t = s.symbols("a b c p q t", real=True)
    M = s.Matrix([[a, c], [c, b]])
    ell = s.Matrix([[p, q]])
    # First variation of log det at a positive definite matrix.
    D = ((1-t)*M+t*ell.T*ell).det()
    equal(s.diff(D, t).subs(t, 0)/M.det(), (ell*M.inv()*ell.T)[0]-2)
    equal((2*M).det(), 4*M.det())
    r, h, u = s.symbols("r h u", positive=True)
    equal(2*s.sqrt(h)*s.pi/(2*s.sqrt(h)), s.pi)
    # Radial primitives in the Euclidean limit and on the sphere.
    equal(s.diff(2*(1-h/s.sqrt(h*h+r*r)), r),
          2*r*h/(h*h+r*r)**Q(3, 2))
    primitive = u*s.sqrt(1-t)/s.sqrt(1-t*u*u)
    equal(s.diff(primitive, u), s.sqrt(1-t)/(1-t*u*u)**Q(3, 2))
    equal(primitive.subs(u, 1)-primitive.subs(u, 0), 1)
    print("Determinant variation, ellipse factor and radial integrals OK.")



def margins():
    rho, c, P, m, B, e = s.symbols("rho c P m B e")
    equal(-rho/4+3*rho/4, rho/2)
    equal(1-c*P, 1-c+c*(1-P))
    # The path-law argument uses B>=1 and m<=1.
    excess = m+2*B*e+B*(1-m)-1
    equal(2*B*(1-m+e)-excess, (B+1)*(1-m))
    equal(2*B*rho/(8*B), rho/4)
    # r > U in the sixty-degree comparison, by pi > 3 and sqrt(3) < 2.
    assert Q(3, 12) > 2*(Q(1, 4)-Q(63, 320))
    print("Scale threshold, crossing identity and path-law constants OK.")


if __name__ == "__main__":
    loop()
    angular()
    density()
    margins()
    print("All exact checks passed.")
