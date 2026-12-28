"""Read the integer data directly, integrate both recorded actions, and replay one control.

Usage: python3 -B trace.py anc [--cell]
The default audit does not check positivity. With --cell, the original
checker is also used for the two endpoint bounds of interval 2. The
restriction, final Schur bound, interval test and integration are independent.
Run check_harmonic.py for the full proof.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import argparse
import json
import sys


def require(ok):
    if not ok:
        raise ValueError("inconsistent data")


def read(root, name):
    with open(root / (name + ".json")) as stream:
        value = json.load(stream)
    if name == "pole160":
        files = ["poly_A.json", "poly_E.json", "poly_U.json", "poly_G.json"]
        require(value["poly"] == files)
        columns = []
        for filename in files:
            with open(root / filename) as stream:
                columns.append(json.load(stream))
        require(all(len(c) == 288 for c in columns))
        value["poly"] = [[c[i] for c in columns] for i in range(288)]
    return value


def enclosure(x, places=18):
    unit = 10**places
    lo = x.numerator * unit // x.denominator

    def render(k):
        a, b = divmod(abs(k), unit)
        return ("-" if k < 0 else "") + str(a) + "." + str(b).zfill(places)
    return "[" + render(lo) + ", " + render(lo + 1) + "]"


def pi_bounds():
    def atan(d):
        s = sum(F((-1)**k, (2*k + 1) * d**(2*k + 1)) for k in range(18))
        return s, s + F(1, 37 * d**37)
    a, b = atan(5)
    c, d = atan(239)
    return 16*a - 4*d, 16*b - 4*c


def integrate(root, data, tuned, name, target):
    """Use exact Simpson quadrature on r*f and Boole quadrature on r*G."""
    B, R = data["B"], data["r"]
    q = read(root, name)["q"]
    g = read(root, name + "_controls")
    require(B == 2**50 and len(R) == 145 and len(g) == 144*q)
    D = 3*q**3*10**28
    base = gain = F(0)
    for k, (x, y) in enumerate(zip(R, R[1:])):
        a, b = data["f"][2*k:2*k+2]
        base += F((y-x)*(x*a+(x+y)*(a+b)+y*b), 6*B**3)
        for l in range(q):
            u = q*x + l*(y-x)
            v = u + y-x
            c = g[q*k+l]
            # At t=h/4, the scaled radius and control polynomial
            # have denominators 4*q*B and 64*D respectively.
            total = 0
            for h, w in enumerate([7, 32, 12, 32, 7]):
                p = list(c)
                for _ in range(3):
                    p = [(4-h)*a+h*b for a, b in zip(p, p[1:])]
                total += w*((4-h)*u+h*v)*p[0]
            gain += F((v-u)*total, 90*4*64*(q*B)**2*D)
    boundary = F(0)
    last = tuned["knots"][-1]
    for j in range(1, 160):
        h, t = data["h"][-1][j-1], data["ts"][j]
        if j <= 8:
            h += last[j-1]
            t += tuned["dt"][j-1]
        boundary += F(h, B*(2*j+1)) + F(t, 2*B*(2*j+1)**3)
    c = F(data["c"][-1]+last[8], B)
    total = base+gain+boundary
    lower, upper = pi_bounds()
    require(c >= 0)
    low = 32*total/(upper if total >= 0 else lower) + 4*lower*c
    high = 32*total/(lower if total >= 0 else upper) + 4*upper*c
    require(F(target, 10**12) < low < high < F(target+1, 10**12))
    print(name, "controls", len(g)*4)
    for label, value in [("base", base), ("gain", gain), ("boundary", boundary),
                         ("pole", c), ("total", total), ("action lower", low),
                         ("action upper", high)]:
        print(label, enclosure(value))
    print("margin above printed bound", enclosure(low-F(target, 10**12), 22))


def check_cell(root, data, tuned):
    sys.path.insert(0, str(root.resolve()))
    from compress import compress
    from check_wide import cubic
    h = read(root, "harmonic")
    q, N, l, j, k = h["q"], h["N"], 0, 0, 2
    require(q == 32 and N == 60)
    Z = read(root, "shifts")[k]
    endpoints = [compress(data, i, Z, 9) for i in [4, 5]]
    C = cubic(*endpoints, 9, data, tuned["knots"], 4, tuned["dt"])
    M = [[z[0]*q**3 for z in row] for row in C]
    lam, mu = h["table"][q*k][:2]
    require(len(M) == 24)
    for a, b, z in [(9,18,lam), (19,20,-3*lam), (9,20,mu),
                    (0,22,mu), (20,21,-3*mu), (22,23,3*mu)]:
        M[a][b] += z
        M[b][a] += z
    # At every elimination step keep the full symmetric lower bound.
    for _ in range(18):
        d = M[0][0]
        require(d > 0)
        M = [[M[a][b] - M[a][0]*M[0][b]//d - 24*(a == b)
              for b in range(1, len(M))] for a in range(1, len(M))]
    # Intersect rational tangent lines directly, including the reflected
    # normals at the top. Obtain each upper vertex exactly once.
    x = F(data["r"][k], data["B"])
    center, radius = x*x/9, (1-x*x)/(3*x)
    ns = [(F(N*N-i*i, N*N+i*i), F(2*i*N, N*N+i*i)) for i in range(N+1)]
    ns.extend([(-a,b) for a,b in ns[-2::-1]])
    verts = []
    for (a,b),(c,d) in zip(ns, ns[1:]):
        den = a*d-b*c
        verts.append((center+radius*(d-b)/den, radius*(a-c)/den))
    points = [(a,b,F(0)) for a,b in verts]
    edges = [(verts[0][0],-verts[0][1])] + verts + [(verts[-1][0],-verts[-1][1])]
    for (a,b),(c,d) in zip(edges, edges[1:]):
        points.append(((a+c)/2, (b+d)/2, F(3*mu,4)*((a-c)**2-(b-d)**2)))

    def at_point(X, Y, extra):
        def real(a, b):
            return (M[a][b]+X*(M[a+2][b]+M[a][b+2])
                    + X**2*M[a+2][b+2]+Y**2*M[a+4][b+4])
        a, d, b = real(0,0), real(1,1), real(0,1)+extra
        im = Y*(M[0][5]-M[4][1]+X*(M[2][5]-M[4][3]))
        rad = a*d-im**2
        require(a > 0 and d > 0 and rad >= 0)
        # Compute floor(delta + sqrt(rad)) exactly for either sign of delta.
        def end(delta):
            den = delta.denominator
            return (delta.numerator+isqrt((rad.numerator*den**2)//rad.denominator))//den
        return -end(-b), end(b)
    bounds = [at_point(*point) for point in points]
    lower = max(a for a, b in bounds)
    upper = min(b for a, b in bounds)
    require(lower <= upper == read(root, "harmonic_controls")[q*k+l][j])
    print("cell", k, l, j, "radius numerators", q*data["r"][k],
          q*data["r"][k]+data["r"][k+1]-data["r"][k], "over", q*data["B"])
    print("lambda, mu", lam, mu, "scale", 3*q**3*10**28)
    print("vertices", len(verts), "edge tests", len(edges)-1)
    print("common integer interval", lower, upper)
    print("active upper tests", [i for i, (_, b) in enumerate(bounds) if b == upper])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--cell", action="store_true")
    args = parser.parse_args()
    data, tuned = read(args.root, "pole160"), read(args.root, "tuned")
    integrate(args.root, data, tuned, "frozen", 6224420804236)
    integrate(args.root, data, tuned, "harmonic", 6224440020976)
    if args.cell:
        check_cell(args.root, data, tuned)
