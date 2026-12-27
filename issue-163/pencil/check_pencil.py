#!/usr/bin/env python3
"""Exact checks for Crossings through a point and the filling area of the circle.

Run with Python 3.10+ and SymPy 1.13.3, with assertions enabled.
The proof of the statements on surfaces is in the accompanying text.
"""
from itertools import product
from math import factorial
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O")

Q = s.Rational


def pencil_det(rows):
    """Input three rows (vx, vy, c) with signed cosine c against the fourth loop."""
    if len(rows) != 3 or any(len(row) != 3 for row in rows):
        raise ValueError("Expected three rows of length three")
    return s.factor(s.Matrix(rows).det())


def projection_residual(L, probabilities):
    """Return L - 2 L diag(probabilities) L for a finite symmetric kernel."""
    L = s.Matrix(L)
    if L != L.T or L.rows != len(probabilities):
        raise ValueError("Expected a symmetric kernel and one weight per row")
    if sum(probabilities) != 1 or any(t <= 0 for t in probabilities):
        raise ValueError("Expected positive probability weights")
    return (L - 2*L*s.diag(*probabilities)*L).applyfunc(s.simplify)


def check_pencil():
    a, b, p = s.symbols('a b p')
    moment = s.Matrix([[Q(1,2),0,a], [0,Q(1,2),b], [a,b,p]])
    assert s.expand(factorial(3)*moment.det() -
                    Q(3,2)*(p-2*(a*a+b*b))) == 0
    r, t, u = s.symbols('r t u')
    moment = s.Matrix([[r,t,a], [t,u,b], [a,b,p]])
    assert s.expand(moment.det() - ((r*u-t*t)*p-u*a*a+2*t*a*b-r*b*b)) == 0
    # Verify the determinant expectation with the second moments of each row.
    labels = s.symbols('v0:9')
    poly = s.Poly(s.Matrix(3,3,labels).det()**2, *labels)
    total = 0
    for powers, coeff in poly.terms():
        term = coeff
        for i in range(3):
            j,k = [l for l in range(3) for _ in range(powers[3*i+l])]
            term *= moment[j,k]
        total += term
    assert s.expand(total-6*moment.det()) == 0
    directions = [(1,0),(0,1),(Q(3,5),Q(4,5))]
    rows = [(x,y,x*a+y*b) for x,y in directions]
    assert pencil_det(rows) == 0
    assert pencil_det(rows[:2]+[(Q(3,5),Q(4,5),rows[2][2]+Q(1,7))]) == Q(1,7)
    # A nonuniform sampling of directions with isotropic second moment.
    U = s.Matrix(directions[:2]+[directions[2],(-Q(4,5),Q(3,5))])
    weights = [Q(1,6),Q(1,6),Q(1,3),Q(1,3)]
    L = U*U.T
    assert not any(projection_residual(L,weights))
    assert L.rank() == 2 and all(L[i,i] == 1 for i in range(4))
    assert any(projection_residual(s.eye(4),weights))
    print("OK  determinant expectation, interpolation and rank-two projection")


def check_variation():
    c, d, h, k, l, t = s.symbols('c d h k l t', real=True)
    rem2 = 2*k*(k-l) - 2*c*(d-c)
    assert s.expand(rem2 - (d-c)**2 - (k-l)**2 -
                    (k*k+c*c-d*d-l*l)) == 0
    # For c^2 + k^2 = 1, d/dt sqrt(1-(c cos t+h sin t)^2) at 0
    # is -ch/k. The corresponding quadratic remainder is h^2/(2 k^3).
    assert s.cancel((h*h+c*c*h*h/(k*k))/(2*k)-h*h/(2*k**3) -
                    h*h*(k*k+c*c-1)/(2*k**3)) == 0
    r = s.sqrt(1-(c*s.cos(t)+h*s.sin(t))**2)
    second = s.diff(r,t,2).subs(t,0)
    assert s.simplify(second - c**2/s.sqrt(1-c**2)
                      + h**2/(1-c**2)**Q(3,2)) == 0
    print("OK  exact remainder and second derivative")


def check_bigons():
    h, b, a = s.symbols('h b a')
    chi = 1-2*h
    char_pair = s.pi/2 - a - s.pi*(4*h-8*b)/4
    assert s.expand(2*(2*s.pi*chi/4) - 2*char_pair - (2*a-4*s.pi*b)) == 0
    # (t-pi/2) sin t cos(nt) by product to sum. J(k) is the integral
    # of (t-pi/2) sin(kt) on [0,pi] divided by pi.
    n = s.symbols("n", positive=True, integer=True)
    assert s.factor(-1/(n+1)-1/(1-n)-2/(n*n-1)) == 0
    def J(k):
        return -Q(1+(-1 if k % 2 else 1),2*k) if k else 0
    for k in range(101):
        coefficient = J(1+k)+J(1-k)
        target = 0 if k % 2 == 0 else -Q(1,2) if k == 1 else Q(2,k*k-1)
        assert coefficient == target
    print("OK  characteristic homology term and Fourier coefficients")


def check_tubes():
    u,L,x,y,F = s.symbols('u L x y F', positive=True)
    e = 2/L*(s.integrate(u**2,(u,0,L/3)) +
             s.integrate((L-2*u)**2,(u,L/3,L/2)))
    assert s.simplify(e-L*L/27) == 0
    assert s.simplify(54*(6+s.sqrt(2))**2 < 3000)
    # Model offset sets in the proof with the signs tried independently.
    for a,b in product([-1,1],repeat=2):
        assert abs(a-b) in (0,2)
        assert abs(a-2*b) in (1,3)
    assert s.simplify(s.diff((x-y)/s.sqrt(x),x)-(x+y)/(2*x**Q(3,2))) == 0
    assert s.simplify((4+(4+s.sqrt(2))/s.sqrt(x))**2*x -
                      (4+s.sqrt(2)+4*s.sqrt(x))**2) == 0
    A,B,G,Y,W,g = s.symbols("A B G Y W g")
    diff = g/2-A-((3*g-2)/6+(B+G+2*Y+2*W)/3)
    assert s.expand(3*diff-(1-A-B-G-2*(A+Y+W))) == 0
    print("OK  tube constants and whole-profile identity")


if __name__ == '__main__':
    check_pencil()
    check_variation()
    check_bigons()
    check_tubes()
