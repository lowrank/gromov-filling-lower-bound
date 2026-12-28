"""Algebraic checks for the five-point criterion. Requires Python 3 and SymPy."""
from itertools import combinations, product
import sympy as s

def sample_score(matrix):
    """The ordered five-point integrand. Use SymPy data for exact arithmetic."""
    K = s.Matrix(matrix)
    assert K.shape == (5, 5) and K == K.T
    d3, d4, d5 = [K[:j,:j].det() for j in (3,4,5)]
    return min(d3,0)**2 + d4**2 + d5**2

def cosine_matrix(points, distance, deck):
    """Build (1.2) for a list of points with exact symbolic distances."""
    def angle(x,y):
        return (s.pi + s.Min(s.pi, distance(x,y))
                - s.Min(s.pi,distance(x,deck(y))))/2
    return s.Matrix([[s.cos(angle(x,y)) for y in points] for x in points])

def check():
    # Two appended columns after eliminating the anchor block.
    a,b,z = s.symbols("a b z")
    for r in (1,2,3):
        G = (2*s.eye(r)+s.ones(r,r))/3
        T = s.Matrix(r,2,lambda i,j:s.Rational((i+1)*(j+1),13))
        B = s.Matrix([[a,z],[z,b]])
        K = G.row_join(T).col_join(T.T.row_join(B))
        R = B-T.T*G.inv()*T
        assert s.expand(K[:-1,:-1].det()-G.det()*R[0,0]) == 0
        assert s.expand(K.det()-G.det()*(R[0,0]*R[1,1]-R[0,1]**2)) == 0

    # The abstract ten-point space. Its triangle condition reduces
    # to -1/3 >= cos(2*pi/3) = -1/2 since acos is decreasing.
    r = s.acos(-s.Rational(1,3))
    assert -s.Rational(1,3) >= s.cos(2*s.pi/3)
    def D(x):
        return (x[0],-x[1])
    def dist(x,y):
        if x[0] == y[0]:
            return s.Integer(0) if x==y else s.pi
        return r if x[1]==y[1] else s.pi-r
    points = list(product(range(5),(1,-1)))
    A = cosine_matrix(points,dist,D)
    for i,j in product(range(10),repeat=2):
        assert A[i,j] == -A[i,j^1]
        assert A[i,j] == -A[i^1,j]
    for m in (1,2,3,4):
        for idx in combinations(range(10),m):
            value = A.extract(idx,idx).det()
            assert value>=0 and (m<4 or value==0)
    pos = list(range(0,10,2))
    M = A.extract(pos,pos)
    assert M.det() == -s.Rational(256,243)
    assert sample_score(M) == s.Rational(256,243)**2
    assert sample_score(A.extract(range(5),range(5))) == 0

    # The spherical test and the hyperbolic collar coordinate.
    U = s.Matrix([[1,0,0],[0,1,0],[0,0,1],[s.Rational(3,5),s.Rational(4,5),0],
                  [s.Rational(-2,3),s.Rational(1,3),s.Rational(2,3)]])
    assert sample_score(U*U.T)==0
    t = s.symbols("t",real=True)
    assert s.simplify(s.diff(s.atan(s.sinh(t)),t)-1/s.cosh(t))==0
    assert s.simplify(s.expand_trig(s.sin(2*s.atan(s.exp(-t))))-1/s.cosh(t).rewrite(s.exp))==0
    print("Anchor identities, five-point determinants and collar coordinate passed")

if __name__ == "__main__":
    check()
