"""Exact small rational examples for the terminal problem in Section 7.

Use lengths divided by pi. The returned energy is R / pi**2.
This enumerates simple paths and potential active sets. It is intended
for small networks and uses only the Python 3 standard library.
"""
from fractions import Fraction as Q
from itertools import combinations

def linear(matrix, rhs):
    n = len(rhs)
    A = [[Q(x) for x in row] + [Q(b)] for row,b in zip(matrix,rhs)]
    for i in range(n):
        k = next((j for j in range(i,n) if A[j][i]),None)
        if k is None:
            return None
        A[i], A[k] = A[k], A[i]
        pivot = A[i][i]
        A[i] = [x/pivot for x in A[i]]
        for j in range(n):
            if j != i:
                A[j] = [x-A[j][i]*y for x,y in zip(A[j],A[i])]
    return [row[n] for row in A]

def paths(adj, a, b, visited, used):
    if a == b:
        yield used
        return
    for vertex, index in adj.get(a,[]):
        if vertex not in visited:
            yield from paths(adj,vertex,b,visited|{vertex},used+(index,))

def solve(edges, demands):
    """edges are triples of ends and a_e. Demands give minimal distances."""
    adj = {}
    weights = []
    for i,(x,y,a) in enumerate(edges):
        adj.setdefault(x,[]).append((y,i))
        adj.setdefault(y,[]).append((x,i))
        weights.append(Q(a))
        assert weights[-1] > 0 and x != y
    n = len(edges)
    rows = []
    for a,b,delta in demands:
        for p in paths(adj,a,b,{a},()):
            rows.append(([int(j in p) for j in range(n)],Q(delta)))
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    # Stationarity is w_i/a_i = sum_j multiplier_j * row_ji.
    # Nonnegative path rows automatically give nonnegative w.
    for r in range(min(n,len(rows))+1):
        for tight in combinations(rows,r):
            M = [[sum(a*i*j for a,i,j in zip(weights,x,y))
                  for y,_ in tight] for x,_ in tight]
            lam = linear(M,[b for _,b in tight])
            if lam is None or any(x<0 for x in lam):
                continue
            w = [a*sum(m*x[i] for m,(x,_) in zip(lam,tight))
                 for i,a in enumerate(weights)]
            if not all(dot(x,w) >= b for x,b in rows):
                continue
            cost = sum(x*x/a for x,a in zip(w,weights))
            assert cost == dot(lam,[b for _,b in tight])
            return w,cost
    raise ValueError("No feasible certificate found")

if __name__ == "__main__":
    # Three equatorial terminals, one intermediate component.
    w,cost = solve([(0,3,1),(1,3,1),(2,3,1)],
                   [(i,j,Q(2,3)) for i,j in combinations(range(3),2)])
    assert w == [Q(1,3)]*3 and cost == Q(1,3)
    # Two terminals of distance pi/2, resistances 2 and 3 in series.
    w,cost = solve([(0,1,2),(1,2,3)],[(0,2,Q(1,2))])
    assert w == [Q(1,5),Q(3,10)] and cost == Q(1,20)
    # Put the same chain in parallel with resistance 7.
    w,cost = solve([(0,1,2),(1,2,3),(0,2,7)],[(0,2,Q(1,2))])
    assert cost == Q(1,4)*(Q(1,5)+Q(1,7))
    # A star in which one triangle constraint is inactive.
    w,cost = solve([(0,3,1),(1,3,1),(2,3,1)],
                   [(0,1,Q(1,3)),(0,2,Q(2,3)),(1,2,Q(2,3))])
    assert w == [Q(2,9),Q(2,9),Q(4,9)] and cost == Q(8,27)
    print("Exact graph certificates for two stars, series and parallel passed")
