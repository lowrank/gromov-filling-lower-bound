"""Verify a universal upper bound on the action of radial Fourier forms.
This is a limitation of a proof method. It gives no upper bound on the area
of an isometric filling. Run with Python 3.10 or newer and the standard library.
"""
from fractions import Fraction as F
from math import factorial, isqrt
import gzip
import json
import sys

N = 10**14
DELTA = N//10**8  # bound for the first sine coefficient of q in units of 1/N
H = ((6, 3, 1), (3, 4, 3), (1, 3, 6))  # 30 times degree-two Bernstein mass
I = range(3)
J = (1, 3, 5, 7, 9)
E = 10000
ORDER = 102


def check(test):
    if not test:
        raise ValueError('invalid certificate')


def atan_bounds(a):
    s = sum(F((-1)**k,(2*k+1)*a**(2*k+1)) for k in range(18))
    return s, s+F(1,37*a**37)


PI_LO = 16*atan_bounds(5)[0]-4*atan_bounds(239)[1]
PI_HI = 16*atan_bounds(5)[1]-4*atan_bounds(239)[0]
PI = F(314159265358979323846,10**20)
check(0 < PI_LO < PI_HI < 4 and PI < PI_LO and PI_HI-PI < F(1,10**20))
check(2*(F(18**ORDER,factorial(ORDER))+F(9,10**20)) < F(1,N))


Z = PI/(2*N)
DEN = Z.denominator**(ORDER-1)*factorial(ORDER+2)
MUL = [(-1)**(k//2)*Z.numerator**k*(DEN//(factorial(k+3)*Z.denominator**k))
       for k in range(ORDER)]

def weights(a, b):
    """Moments 2 int cos(j*pi*t/2) B_i(t) dt and the sine analogue for j in J.
    The local Bernstein coordinates are on [a/N,b/N]. Each output is
    within two units of N times the exact integral.
    """
    w = [[[0]*3 for _ in range(2)] for j in J]
    for k in range(ORDER):
        # Integral of the product of t^k with each degree-two basis polynomial.
        r = [0,0,0]
        for l in range(k+1):
            z = a**(k-l)*b**l
            r[0] += (k-l+1)*(k-l+2)*z
            r[1] += 2*(l+1)*(k-l+1)*z
            r[2] += (l+1)*(l+2)*z
        v = 2*(b-a)*MUL[k]
        for i in I:
            for l,j in enumerate(J):
                w[l][k%2][i] += v*(r[i]*j**k)
    return [[[x//DEN for x in row] for row in pair] for pair in w]


def check_row(row, m):
    check(len(row) == m and all(type(x) is int for x in row))


def controls(k, j, D, q, dx, du):
    """Floor both negative derivatives at scale N. q already has this scale."""
    d = [r[2*j:2*j+3] for r in D[2*k:2*k+3]]
    p = [r[2*j:2*j+3] for r in q[2*k:2*k+3]]
    def deriv(v, i, h):
        return (2*N*(v[i//2]-v[1+(i+1)//2])//((1+(i%2))*h))
    cols = list(zip(*d))
    A = [[deriv(cols[l],i,dx) for l in I] for i in I]
    B = [[deriv(d[i],l,du) for l in I] for i in I]
    return A,B,p


def mass(a,b):
    return sum(H[i][j]*a[i]*b[j] for i in I for j in I)


def square_integral(a, err):
    """Upper bound for 900 N^2 times the unit-square mean of a^2."""
    val = 0
    for i in I:
        for j in I:
            val += H[i][j]*mass(a[i],a[j])
    return val+900*err*(2*max(abs(x) for row in a for x in row)+err)


def run(data):
    X,U,D,q = (data[key] for key in ('X','U','D','q'))
    n,m = len(X)-1,len(U)-1
    check(n>0 and m>0)
    for grid in [X,U]:
        check_row(grid,len(grid))
        check(grid[0]==0 and all(a<b for a,b in zip(grid,grid[1:])))
    check(U[-1]==N)
    for net in [D,q]:
        check(len(net)==2*n+1)
        for row in net:
            check_row(row,2*m+1)
    check(all(row[-1]==0 for row in D) and not any(D[-1]))
    for j in range(m):
        check(D[0][2*j]==N-U[j] and 2*D[0][2*j+1]==2*N-U[j]-U[j+1])
    table = [weights(a,b) for a,b in zip(U,U[1:])]
    main = rowcost = diag = 0
    low = [0]*len(J)
    err = 0
    for k in range(n):
        dx = X[k+1]-X[k]
        # The three rows are the quadratic Bernstein controls on this strip.
        V, Q, EA, EB = [[0]*3 for _ in range(4)]
        Am = [[0]*3 for _ in J]
        Bm = [[0]*3 for _ in J]
        A1,B1 = Am[0],Bm[0]
        AA = QQ = 0
        for j in range(m):
            du = U[j+1]-U[j]
            A,B,p = controls(k,j,D,q,dx,du)
            for i in I:
                for l in I:
                    a,b,v = A[i][l], B[i][l], p[i][l]
                    for r,(c,s) in enumerate(table[j]):
                        Am[r][i] += a*c[l]
                        Bm[r][i] += v*s[l]
                    EA[i] += 2*abs(a)
                    EB[i] += 2*abs(v)
                    Q[i] = max(Q[i],abs(v)+DELTA)
                    V[i] = max(V[i],(abs(a)+1)**2+(abs(b-v)+1+DELTA)**2)
            AA += 2*du*square_integral(A,1)
            QQ += 2*du*square_integral(p,0)
        lo,hi = [], []
        for i in I:
            check(abs(B1[i])+EB[i]<=DELTA*N)
            # |a/N - true A| <= 1/N, and the exact cosine weights sum to < 2.
            error = EA[i]+2*N
            lo.append((A1[i]-error)//N)
            hi.append((A1[i]+error)//N+1)
        check(min(lo)>=0)
        main += dx*sum(V)
        rowcost += dx*2*mass(hi,Q)
        AA -= 30*N*mass(lo,lo)
        check(max(EA)+3*N<=N*E and max(EB)+N<=N*E)
        for mode in range(1,len(J)):
            a=[v//N for v in Am[mode]]
            b=[v//N for v in Bm[mode]]
            ga=max(map(abs,a))
            gb=max(map(abs,b))
            AA -= 30*N*(mass(a,a)-30*E*(2*ga+E))
            QQ -= 30*N*(mass(b,b)-30*E*(2*gb+E))
            low[mode] += dx*mass(a,b)
            err += dx*30*E*(ga+gb+E)
        check(AA>=0 and QQ>=0)
        diag += dx*(isqrt(AA*QQ)+1)
    return F(main,3*N**3), F(rowcost,30*N**3), F(sum(map(abs,low))+err,30*N**3), F(diag,900*N**4)


if __name__=='__main__':
    with gzip.open(sys.argv[1]) as stream:
        data = json.load(stream)
    parts = run(data)
    print('Grid',len(data['X'])-1,len(data['U'])-1)
    print('Area cost upper bounds in units of 10^-12')
    for name,cost in zip(('main','first row','low diagonal','tail diagonal'),parts):
        print(name, (10**12*PI_HI**2*cost)//1+1)
    value = PI_HI**2*sum(parts)
    check(value*10**12 < 6268771043051)
    check((2*PI_LO-value)*10**12 > 14414264129)
    print('Strict upper limit in units of 10^-12', (10**12*value)//1+1)
    print('Strict shortfall from 2 pi in units of 10^-12', (10**12*(2*PI_LO-value))//1)
