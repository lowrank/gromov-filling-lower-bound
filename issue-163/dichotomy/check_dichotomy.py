#!/usr/bin/env python3
"""Exact scalar checks for A spectral alternative for the filling problem of the circle.

Use Python 3 with SymPy 1.13.3. These computations check algebra and
constants. The surface arguments, compactness and limit passages are
mathematical proofs in the paper.
"""
import sympy as s
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Run without -O. The tests use assert.")


def equal(lhs, rhs):
    residual = s.factor(s.together(lhs - rhs))
    assert residual == 0, residual


def scalar_test():
    u, x, y = s.symbols("u x y", nonnegative=True)
    delta = s.symbols("delta", positive=True)
    # The moment recurrence determined by the odd polarization.
    j = s.symbols("j", integer=True, positive=True)
    # The uniform even moments are 1/(2*j+1).
    equal((2*j-1)*(1/(2*j-1)-1/(2*j+1)), 2/(2*j+1))
    # The multiplier in the conformal enlargement, with u=min(x,1).
    d = 1-(1-delta)**2*u
    equal(d-(2*delta-delta**2), (1-delta)**2*(1-u))
    equal(x+y-1-((1-delta)**2*y-d), (x-u)+(2*delta-delta**2)*(u+y))
    # Transfer of the normalization and Dirichlet budgets.
    equal((2-(1-Q(1, 3)))+Q(2, 3), 2)
    print("Scalar recurrence, conformal enlargement and combined energy verified.")


def graph_test():
    t, x, y, w, m, r = s.symbols("t x y w m r", positive=True)
    p, z = s.symbols("p z", real=True)
    q = 1+t*x
    a = s.Matrix([p, z])
    metric = s.eye(2)/q + t*(a*a.T)/q**2
    equal(metric.det(), (1+t*(x+p*p+z*z))/q**3)
    # Eliminate y via w^2 = 1+t*y/q, so no square-root simplifications
    # are needed in the exact (non-asymptotic) remainder.
    expansion = 1+t*(y/2-x)+t**2*(
        x*x/q - x*y*(2+t*x)/(2*q*q) - y*y/(2*q**3*(1+w)**2))
    equal(expansion.subs(y, (w*w-1)*q/t), w/q)
    density = s.sqrt(1+t*(x+y))/q**Q(3, 2)
    u = s.symbols("u", nonnegative=True)
    sphere_primitive = u*s.sqrt(1+3*t)/s.sqrt(1+3*t*u*u)
    equal(s.diff(sphere_primitive, u), s.sqrt(1+3*t)/(1+3*t*u*u)**Q(3, 2))
    equal(sphere_primitive.subs(u, 1)-sphere_primitive.subs(u, 0), 1)
    expected = 1+t*(y/2-x)+t*t*(x**2-x*y-y**2/8)
    equal(s.series(density, t, 0, 3).removeO(), expected)
    equal(8*(m-Q(2, 3)*m), Q(8, 3)*m)
    equal(m+2*Q(2, 3)*m+Q(8, 3)*m-9, 5*m-9)
    m0 = (9+36*r*r)/5
    equal(5*m0-9, (6*r)**2)
    ratio = 8*m/(3*(m-1))
    equal(s.diff(ratio, m), -8/(3*(m-1)**2))
    equal(ratio.subs(m, m0), 6-30*r*r/(1+9*r*r))
    print("Graph area factor, exact remainder and fourth-moment gap verified.")


def crossing_test():
    u, a, h, k = s.symbols("u a h k", positive=True)
    j = s.symbols("j", integer=True, positive=True)
    kernel = Q(4, 3)-s.pi*u/2  # u=abs(sin(theta))
    equal(kernel**2, Q(16, 9)-Q(8, 3)*s.pi*u/2+s.pi**2*u**2/4)
    def weight(n):
        return 1/(4*n**2-1)

    # Integrate the product-to-sum formula on [0, pi].
    # Each odd sine frequency m has integral 2/m.
    equal((2/(1+2*j)+2/(1-2*j))/2, -2*weight(j))
    equal(weight(s.Integer(1)), Q(1, 3))
    equal(2*weight((a+1)/2), 2/(a*(a+2)))
    equal(weight(a/2)+weight(a/2+1), 2/((a-1)*(a+3)))
    equal((a-1)*(a+3)-a*a, 2*(a-2)+1)
    equal(s.summation(2/((2*j-1)*k)**2, (j, 1, s.oo)), s.pi**2/(4*k*k))
    # The two adjoint estimates and their conversion to eigenvalues.
    equal(Q(3, 4)*s.sqrt(Q(8, 3)), s.sqrt(Q(3, 2)))
    B = 2/s.sqrt(s.pi)*(1+s.pi/s.sqrt(12)*s.sqrt(3))
    equal(8*(2*s.sqrt(Q(3, 2))*B+Q(3, 4)),
          6+16*s.sqrt(6/s.pi)*(1+s.pi/2))
    equal(8*(1-Q(3, 4)*(Q(1, 3)+h)), 6-6*h)
    print("Angular kernel, block weights, infinite sum and eigenvalue constants verified.")


def distance_test():
    # Unit vectors at beta, -beta, 0 and pi/2, measured from t.
    # Write c=cos(beta), d=sin(beta), and reduce using c^2+d^2=1.
    c, d, x, y, a, eps, n, r = s.symbols("c d x y a eps n r", real=True)
    z = [c*x+d*y, c*x-d*y, x, y]
    b = [1, 1, -2*c*c, -2*d*d]
    equal(sum(b).subs(d**2, 1-c**2), 0)
    equal(sum(w*v*v for w, v in zip(b, z)), 0)
    equal(a+(1-a), 1)
    equal((a-(1-a)).subs(a, s.cos(x)**2), s.expand_trig(s.cos(2*x)))
    # Finite rank inequality and the perturbation of a null vector.
    equal(n+n*(n-1)*(Q(1, 3)-r)-n*n/3, n*(Q(2, 3)-(n-1)*r))
    equal(2*(eps/2)*eps-2*(eps/2)**2, eps**2/2)
    equal(2*(eps/2)**2, eps**2/2)
    print("Round four-position relation, trace inequality and five-point margin verified.")


if __name__ == "__main__":
    scalar_test()
    graph_test()
    crossing_test()
    distance_test()
    print("All exact checks passed.")
