import gzip, json, sys
from fractions import Fraction as Q

B, L, n = 2**43, 76, 72
J = range(L)

def check(ok):
    if not ok:
        raise ValueError("certificate failed")

def row(x, m):
    check(len(x) == m and all(type(a) is int for a in x))

def weight(v, p):
    row(v, len(v))
    row(p, len(p))
    check(v[0] > 0)
    a, b = v[:0:-1] + v, p[:0:-1] + p
    m = len(v) + len(p) - 2
    w = [0] * (2*m + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            w[i+j] += x*y
    e = abs(B**2 - w[m]) + 2*sum(map(abs, w[m+1:]))
    u = sum(x*y for x, y in zip(w[len(v)-1:], b))
    g = B**4 - e**2 - 2*p[0]*B**3 + B*u
    check(e < B**2 and g >= 0)
    return e, g

def positive(A):
    low = A[0][0]
    for k in range(2*L):
        d = A[k][k]
        check(d > 0)
        low = min(low, d)
        for i in range(k+1, 2*L):
            x = A[i][k]
            for j in range(k+1, i+1):
                A[i][j] -= x*A[j][k] // d
            A[i][i] -= 2*L
    return low

def transpose(A):
    return list(zip(*A))

def mul(A, B0):
    cols = transpose(B0)
    return [[sum(u*v for u, v in zip(x, y)) for y in cols] for x in A]

with gzip.open(sys.argv[1], "rt") as src:
    c = json.load(src)
r, h, f, t = (c[key] for key in ("r", "h", "f", "ts"))
row(r, n+1)
row(f, 2*n)
row(t, L)
check(c["B"] == B and r[0] == t[0] == 0 and r[n] == B)
check(len(h) == n+1 and len(c["poly"]) == 2*n)
for x in h:
    row(x, L-1)
q = sum(Q(h[n][a-1], B*(2*a+1)) + Q(t[a], 2*B*(2*a+1)**3)
        for a in range(1, L))
stats = []
for i, (v, p) in enumerate(c["poly"]):
    k, side = divmod(i, 2)
    z = k + side
    d = r[k+1] - r[k]
    check(d > 0)
    e, g = weight(v, p)
    v = v + [0]*(2*L)
    C = [[v[abs(a-b)] + v[a+b+1] for b in J] for a in J]
    S = [[v[abs(a-b)] - v[a+b+1] for b in J] for a in J]
    U = [[0]*L for a in J]
    U[0][0] = d*f[i]
    for a in range(1, L):
        y = h[z][a-1]
        U[0][a] = d*y + r[z]*(h[k+1][a-1] - h[k][a-1])
        U[a][0] = d*(2*a+1)*y
        U[a][a] = d*t[a]
    Z = mul(mul(C, U), S)
    scale = d*B**2
    A = [[scale*x for x in X] + Y for X, Y in zip(C, Z)]
    A += [list(Y) + [scale*x for x in X] for Y, X in zip(transpose(Z), S)]
    stats.append((e, g, positive(A)))
    q += Q(d*f[i]*(r[k]+r[k+1]+r[z]), 6*B**3)
es, gs, pivots = zip(*stats)
print(len(stats), max(es), min(gs), min(pivots))
check(606959036372622626 < 10**18*q < 606959036372622627)
print("verified")
