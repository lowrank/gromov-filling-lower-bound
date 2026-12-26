"""Integer certificate for the quadratic radial primitive.
Run python3 -B check_harmonic.py 3 in this directory.
"""
from check_wide import S, vertices, cubic, upper_schur, Q, isqrt, check, row
import gzip
import json
from check_pole import area_floor
from compress import load_base, run
import sys


def read(name):
    with gzip.open(name + ".json.gz") as f:
        return json.load(f)


def positions(r, B, N):
    # The upper-half vertices in order from east to west.
    z = list(vertices(r, B, N))
    v = z[::2] + z[1::2][::-1]

    def reflect(p):
        a, b, d = p
        return a, -b, d

    for a, b, d in v:
        yield a, b, d, 0
    # Midpoint of each edge and numerator of ((delta X)^2-(delta Y)^2)/4
    # in units of 1/(2*d*D)^2.
    for (a, b, d), (A, B, D) in zip([reflect(v[0])] + v, v + [reflect(v[-1])]):
        yield a*D+A*d, b*D+B*d, 2*d*D, (a*D-A*d)**2-(b*D-B*d)**2


def score(H, points, lam, mu):
    # Before Schur elimination, include the true quadratic on the lift.
    n = len(H) - 6
    if lam or mu:
        check(n == 18)
        for u, v, z in ((9, n, lam), (n+1, n+2, -3*lam),
                        (9, n+2, mu), (0, n+4, mu),
                        (n+2, n+3, -3*mu), (n+4, n+5, 3*mu)):
            H[u][v] += z
            H[v][u] += z
    A = upper_schur(H, n)

    def interval(X, Y, d, edge):
        def at(i, j):
            return -(A[i][j]*d*d + (A[i+2][j]+A[i][j+2])*d*X
                     + A[i+2][j+2]*X*X + A[i+4][j+4]*Y*Y)

        a, b, c = at(0, 0), at(0, 1) + 3*mu*edge, at(1, 1)
        h = -Y*((A[0][5]-A[4][1])*d + (A[2][5]-A[4][3])*X)
        check(min(a, c) > 0 and a*c >= h*h)
        s = isqrt(a*c-h*h)
        return -((s-b)//(d*d)), (b+s)//(d*d)

    intervals = [interval(*p) for p in points]
    g = min(b for a, b in intervals)
    check(g >= max(a for a, b in intervals))
    return g


def weights(q, l, j):
    # Coefficients of (q-l+l*z)^(3-j) (q-l-1+(l+1)*z)^j.
    w = [1]
    for t in [l]*(3-j)+[l+1]*j:
        w = [(q-t)*a+t*b for a, b in zip(w+[0], [0]+w)]
    return w


def correction(data, records, params, harmonic, frozen=False):
    B, r = data["B"], data["r"]
    q, N, table = harmonic["q"], harmonic["N"], harmonic["table"]
    check(type(q) is int and type(N) is int and min(q, N) > 0)
    m, knots, dt = params["m"], params["knots"], params["dt"]
    check(m == 9 and len(knots) == len(r))
    for z in knots:
        row(z, 3*m)
    row(dt, m-1)
    check(all(not any(z) for z in knots[:3]))
    check(len(table) == q*(len(r)-1))
    for z in table:
        row(z, 8)
    check(all(not any(z) for z in table[:2*q]))
    scale = 3*q**3*S
    delta, controls = 0, []
    for k, (x, y) in enumerate(zip(r, r[1:])):
        i = 2*k
        if k >= 2:
            check(min(data["pole"][i:i+2]) > 0)
        C = cubic(records[i], records[i+1], m, data, knots, i, dt)
        for l in range(q):
            u = q*x+l*(y-x)
            v = u+(y-x)
            points = list(positions(q*x if frozen else u, q*B, N)) if k >= 2 else [(0, 0, 1, 0)]
            values = table[k*q+l]
            g = []
            for j in range(4):
                a, b, c, d = weights(q, l, j)
                H = [[a*w+b*t+c*h+d*z for w,t,h,z in line] for line in C]
                g.append(score(H, points, *values[2*j:2*j+2]))
            controls.append(g)
            delta += (v-u)*sum(((4-j)*u+(j+1)*v)*z for j,z in enumerate(g))
    gain = Q(delta, 20*(q*B)**2*scale)
    boundary = sum(Q(knots[-1][j-1], B*(2*j+1)) for j in range(1,m))
    boundary += sum(Q(t, 2*B*(2*a+3)**3) for a,t in enumerate(dt))
    return gain+boundary, Q(knots[-1][m-1], B), controls


def verify(data, base, c, records):
    for name, q0, N0, target in [
        ("frozen", 2, 64, 6224420804236),
        ("harmonic", 32, 60, 6224440020976),
    ]:
        obj = read(name)
        check(obj["q"] == q0 and obj["N"] == N0)
        q, p, controls = correction(data, records, read("tuned"), obj, name == "frozen")
        check(c+p >= 0)
        value = area_floor(base+q, c+p)
        print(name, "strict lower bound in units of 10^-12", value, flush=True)
        check(value == target)
        check(controls == read(name + "_controls"))
    print("Every coefficient verified")


if __name__ == "__main__":
    data, shifts = load_base()
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    verify(data, *run(data, shifts, 9, jobs))
