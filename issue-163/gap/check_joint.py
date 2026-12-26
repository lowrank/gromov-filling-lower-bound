"""Prove the coupled pole bound with integers and rationals only.

python3 -B check_joint.py pole160.json.gz shifts.json.gz 4
The two inputs store integer data at scale B. The optional argument is
the number of worker processes. This file imports check_pole.py.
"""
from fractions import Fraction as Q
import gzip
import json
from math import isqrt
from multiprocessing import Pool
import sys

from check_pole import area_floor, blocks, check, integer_matrix, radial_data, row


def upper_schur(A, n):
    """An upper bound for the NEGATIVE Schur complement of the leading n rows."""
    size = len(A)
    for k in range(n):
        d = A[k][k]
        check(d > 0)
        for i in range(k+1, size):
            y = A[i]
            x = y[k]
            for j in range(k+1, i+1):
                y[j] -= x*A[j][k]//d
            y[i] -= size
    return [[-A[max(i, j)][min(i, j)] for j in range(n, size)] for i in range(n, size)]


def compress(data, i, Z):
    parts = blocks(data, i)
    C, S, _, _, _, step = parts
    B, P, L = data["B"], data["pole"][i], len(C)-1
    n = 2*(L+1)
    check(len(Z) == n)
    for v in Z:
        row(v, 2)
    if P == 0:
        check(Z[L] == [0, 0])
    A = integer_matrix(data, i, parts)
    fac = L*step*(B-P)
    weight = fac*B*(B-P)
    # Append the transpose of weight diag(C,-S)/(B-P) [E,Z/B].
    A.append([fac*B*x for x in C[0]] + [0]*(L+1) + [0]*4)
    A.append([0]*(L+1) + [-fac*B*x for x in S[0]] + [0]*4)
    for b in range(2):
        a = [v[b] for v in Z[:L+1]]
        bvec = [v[b] for v in Z[L+1:]]
        lhs = [fac*sum(x*y for x, y in zip(c, a)) for c in C]
        rhs = [-fac*sum(x*y for x, y in zip(s, bvec)) for s in S]
        A.append(lhs + rhs + [0]*4)
    return weight, upper_schur(A, n)


def initialize(pole, shifts):
    global DATA, ZS
    DATA, ZS = pole, shifts


def task(i):
    return compress(DATA, i, ZS[i//2])


def run(data, shifts, jobs):
    base, c1, count = radial_data(data)
    check(len(shifts)*2 == count and jobs > 0)
    if jobs == 1:
        initialize(data, shifts)
        result = list(map(task, range(count)))
    else:
        with Pool(jobs, initialize, (data, shifts)) as pool:
            result = list(pool.imap(task, range(count)))
    return base, c1, result


def quadratic(record):
    """Coefficients of (I+s U_ez)^T U_ee^{-1}(I+s U_ez)-s^2 U_zz."""
    w, U = record
    a, b, c = U[0][0], U[0][1], U[1][1]
    det = a*c-b*b
    check(a > 0 and det > 0)
    R = range(2)
    H = [[c, -b], [-b, a]]
    T = [[sum(H[i][k]*U[k][2+j] for k in R) for j in R] for i in R]
    def coeffs(i, j):
        return (Q(w*H[i][j], det), Q(T[i][j]+T[j][i], det),
                Q(sum(U[2+i][k]*T[k][j] for k in R)-det*U[2+i][2+j], w*det))
    return [coeffs(0, 0), coeffs(0, 1), coeffs(1, 1)]


SCALE = 10**24


def cubic(left, right):
    """Bernstein coefficients of a lower 2 by 2 cubic at scale SCALE."""
    out = []
    for j, (v, u) in enumerate(zip(quadratic(left), quadratic(right))):
        a, b, c = v
        d, e, f = u
        poly = (a, (2*a+b+d-e+f)/3, (a+b+c+2*d-e)/3, d)
        out.append([x*SCALE//1-int(j != 1) for x in poly])
    return out


def halves(M):
    """Cubic Bernstein coefficients on both halves, scaled by eight."""
    left = []
    right = []
    for a, b, c, d in M:
        mid = a+3*b+3*c+d
        left.append([8*a, 4*(a+b), 2*(a+2*b+c), mid])
        right.append([mid, 2*(b+2*c+d), 4*(c+d), 8*d])
    return left, right


def controls(half):
    """A cubic gain certified by the four 2 by 2 coefficient matrices."""
    a, b, d = half
    check(min(a+d) > 0)
    g = [v+isqrt(u*w) for u, v, w in zip(a, b, d)]
    for i in range(4):
        check(a[i]*d[i] >= (b[i]-g[i])**2)
    return g


def integrate(data, result):
    r, B = data["r"], data["B"]
    delta = 0
    for k, (x, y) in enumerate(zip(r, r[1:])):
        pair = cubic(result[2*k], result[2*k+1])
        for half, a, b in zip(halves(pair), (2*x, x+y), (x+y, 2*y)):
            g = controls(half)
            delta += (b-a)*sum(((4-j)*a+(j+1)*b)*v for j, v in enumerate(g))
    return Q(delta, 20*(2*B)**2*(8*SCALE))


def report(data, base, c1, result):
    delta = integrate(data, result)
    check(delta > 0)
    print("Intervals", len(result)//2)
    print("Endpoint matrices", len(result))
    print("Base bound in units of 10^-12", area_floor(base, c1))
    print("Floor of 10^24 times the action increment", delta*10**24//1)
    print("Strict area bound in units of 10^-12", area_floor(base+delta, c1))
    print("verified")


if __name__ == "__main__":
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    with gzip.open(sys.argv[1]) as src:
        data = json.load(src)
    with gzip.open(sys.argv[2]) as src:
        shifts = json.load(src)
    report(data, *run(data, shifts, jobs))
