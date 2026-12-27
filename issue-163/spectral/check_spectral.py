"""Scalar calculations and an exact example of ellipse reconstruction.

Run with Python 3 and SymPy 1.13.3. The geometry, functional analysis
and probability limits are proved in spectral.pdf.
"""
from itertools import combinations
import sympy as sp

Q = sp.Rational


def zero(expr):
    if isinstance(expr, sp.MatrixBase):
        for entry in expr:
            zero(entry)
        return
    if sp.factor(expr) != 0:
        raise AssertionError(expr)


def constants():
    C, s, t, k, z, a, eps = sp.symbols("C s t k z a eps", real=True)
    zero(8*(1 - 1/(2*s)) - (8 - 4/s))
    zero((8 - 4/s).subs(s, sp.pi**2/(2*C)) - (8 - 8*C/sp.pi**2))
    zero((k**2 - 1) - Q(4, 5)*(k**2 + 1) - (k**2 - 9)/5)
    # Laplacian of log(1-f+a) plus the area density, divided by sigma^2.
    zero(1 + 2*z/(1-z+a) - (1-z**2)/(1-z+a)**2 -
         a*(2+a)/(1-z+a)**2)
    for j in range(80):
        mean = lambda n: Q(1, n+1) if n % 2 == 0 else sp.Integer(0)
        if j:
            zero(j*mean(j-1) - (j+2)*mean(j+1))
        else:
            zero(mean(1))
    # The odd Fourier tail and the two errors after fitting a frame.
    l = sp.symbols("l", positive=True, integer=True)
    zero(2/((2*l+1)**2-1) - (1/l - 1/(l+1))/2)
    zero(Q(1, 2)/8 + Q(1, 4) - Q(5, 16))
    zero(Q(1, 2)*Q(9, 8) + Q(1, 4) - Q(13, 16))
    # Strict rational upper bounds for the three radicals in the crossing error bound.
    x, y, z = Q(10, 7), Q(9, 4), Q(29, 8)
    assert x*x > 2 and y*y > 5 and z*z > 13
    assert x*(y/4+z/2+1) < 5 and 6*5 == 30
    # Dual inequality with integral v*f^2 bounded above by eps-k/2.
    zero(2+eps-(2+k*t)*(1+t*(eps-k/2)) -
         ((1-(2+k*t)*t)*eps+k**2*t**2/2))
    assert 1-(2+Q(1, 4))*Q(1, 4) > 0
    t0 = Q(1, 9)
    assert 2*t0*(2+t0)/(3+t0) == Q(19, 126) < Q(1, 6)
    z = sp.Symbol("v", real=True)
    zero(sp.integrate(sp.sin(t)*sp.sin(2*t), (t, 0, sp.pi/2)) - Q(2, 3))
    zero(1+(2+k*t)*(1+t*z) - ((3+k*t)+(2+k*t)*t*z))
    print("Eigenvalue, logarithmic mass, Fourier and density calculations verified.")


def frame(a, b):
    """First two columns of a rational orthogonal reflection."""
    v = sp.Matrix([a, b, 1])
    U = sp.eye(3) - 2*v*v.T/v.dot(v)
    zero(U.T*U-sp.eye(3))
    return U[:, :2]


def symmetric_row(x):
    a, b, c = x
    return [a*a, b*b, c*c, 2*a*b, 2*a*c, 2*b*c]


def reconstruction():
    # A nonspherical ellipsoid, with a rational linear change of coordinates.
    S = sp.Matrix([[1, 2, 0], [0, 3, -1], [1, 0, 2]])
    P = S.inv().T*S.inv()
    # Choose planes in general position, i.e. every three normals independent.
    A, normals = [], []
    for a in range(1, 70):
        B = S*frame(a, a*a+2)
        w = B[:, 0].cross(B[:, 1])
        if all(u.cross(v).dot(w) != 0 for u, v in combinations(normals, 2)):
            A.append(B)
            normals.append(w)
        if len(A) == 20:
            break
    assert len(A) == 20
    for B in A:
        zero(B.T*P*B-sp.eye(2))
    # Erase edges within five separate groups of four. Each vertex
    # retains 16/20 neighbors. The worst fourfold overlap is 4/20.
    N = [{j for j in range(20) if i//4 != j//4} for i in range(20)]
    assert min(len(set.intersection(*(N[i] for i in I)))
               for I in combinations(range(20), 4)) == 4
    first = (0, 4, 8)
    common = set.intersection(*(N[i] for i in first))
    assert len(common) == 8
    # On each ellipse sample three vectors. Reconstruct the six unknown
    # entries from the restrictions on the three seed planes only.
    rows = []
    for i in first:
        for e in (sp.Matrix([1, 0]), sp.Matrix([0, 1]),
                  sp.Matrix([Q(3, 5), Q(4, 5)])):
            rows.append(symmetric_row(A[i]*e))
    R = sp.Matrix(rows)
    assert R.rank() == 6
    p = (R.T*R).inv()*R.T*sp.ones(len(rows), 1)
    zero(R*p-sp.ones(len(rows), 1))
    recovered = sp.Matrix([[p[0], p[3], p[4]], [p[3], p[1], p[5]],
                           [p[4], p[5], p[2]]])
    zero(P-recovered)
    # Propagate to common neighbors and then to all remaining vertices.
    left_inverses = [(B.T*B).inv()*B.T for B in A]
    known = set(first)
    for group in (sorted(common), sorted(set(range(20))-common-known)):
        proved = set()
        for i in group:
            neighbors = sorted(known & N[i])[:3]
            assert len(neighbors) == 3
            binary = []
            for j in neighbors:
                x = normals[i].cross(normals[j])
                vi, vj = left_inverses[i]*x, left_inverses[j]*x
                zero(A[i]*vi-x)
                zero(A[j]*vj-x)
                zero(vi.dot(vi)-vj.dot(vj))
                zero(x.dot(recovered*x)-vi.dot(vi))
                binary.append([vi[0]**2, vi[1]**2, 2*vi[0]*vi[1]])
            assert sp.Matrix(binary).det() != 0
            zero(A[i].T*recovered*A[i]-sp.eye(2))
            proved.add(i)
        known.update(proved)
    assert len(known) == 20
    print("One quadratic form recovered from 3 planes and propagated to 17 others.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    constants()
    reconstruction()
