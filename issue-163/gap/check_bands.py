"""Enclose the latitude losses of the coupled pole calibration by integers.
Pass pole160.json.gz and controls.json.gz, with the original check_pole.py
and check_joint.py next to these scripts. --rebuild also derives the controls
by the full matrix replay. No numerical integration.
"""
import gzip
import json
import sys
from fractions import Fraction as Q
from hashlib import sha256
import check_ceiling as iv
from check_ceiling import I, rat, check, load_data
from check_pole import radial_data
from check_joint import run, cubic, halves, controls, SCALE

iv.D = D = 1 << 1024
PI = 16*iv.atan(5)-4*iv.atan(239)


def arc(z):
    v = z/(1+(1-z*z).sqrt())
    check(v.b*2 <= D)
    x, s = v, rat(0)
    for n in range(64):
        s += x/(2*n+1)
        x = -x*v*v
    return PI/2-2*(s+I(0, x.b)/129)


def coeff(znum, m):
    z = rat(znum, 100)
    w = rat(100-znum, 100+znum)
    t, a, b = rat(1), rat(0), rat(0)
    for i in range(25000):
        a += t
        v = (w*(2*i+1))/(2*i+2)
        b += t*v
        t = t*v*v
        if t.b < 1024:
            break
    tail = I(0, t.b)/(1-w*w)
    a += tail
    b += tail
    rho = (1-z*z).sqrt()
    out = []
    for i in range(1, m+1):
        out.append(PI*rho*(a-b)/((1+z)*(4*i-2)))
        a, b = b, (4*i*(1+z*z)*b/(1-z*z)-(2*i-1)*a)/(2*i+1)
    return out


def ball(q):
    return rat(q.numerator, q.denominator)


def radial(d, control):
    B = d["B"]
    accum = Q(0)
    pieces = []
    for i, (x, y) in enumerate(zip(d["r"], d["r"][1:])):
        delta = Q(y-x, 2*B)
        for l in (0, 1):
            X = Q(x, B)+l*delta
            a, b, c, e = [Q(u, 8*SCALE) for u in control[i][l]]
            v = [a, 3*(b-a), 3*(a-2*b+c), e-a+3*b-3*c]
            f = d["f"]
            slope = Q(f[2*i+1]-f[2*i], 2*B)
            v[0] += Q(f[2*i], B)+l*slope
            v[1] += slope
            poly = [accum]+[Q(0)]*5
            for m, value in enumerate(v):
                poly[m+1] += X*delta*value/(m+1)
                poly[m+2] += delta*delta*value/(m+2)
            pieces.append((i, X, delta, poly))
            accum = sum(poly)
    return pieces, accum


def cap(d, data, znum):
    pieces, area = data
    if znum == 0:
        return area
    if znum == 100:
        return rat(0)
    B, r = d["B"], d["r"]
    g = coeff(znum, len(d["ts"]))
    R = g[0]
    i, X, h, poly = next(a for a in pieces
                         if ball(a[1]).b < R.a and R.b < ball(a[1]+a[2]).a)
    s = (R-ball(X))/ball(h)
    value = rat(0)
    for coeffi in reversed(poly):
        value = value*s+ball(coeffi)
    t = (B*R-r[i])/(r[i+1]-r[i])
    def mix(a, b):
        return (a+t*(b-a))/B
    value += R*mix(d["c"][i], d["c"][i+1])*PI*arc(rat(znum, 100))/4
    for l in range(1, len(g)):
        y = mix(d["h"][i][l-1], d["h"][i+1][l-1])
        value += (2*l+1)*g[l]*(R*y+g[l]*d["ts"][l]/(2*B))
    return 32*value/PI


def check_bands(d, control):
    pieces, q = radial(d, control)
    B = d["B"]
    q += sum(Q(h, B*j)+Q(t, 2*B*j**3) for j,h,t in
             zip(range(3, 2*len(d["ts"]), 2), d["h"][-1], d["ts"][1:]))
    check((q-radial_data(d)[0])*10**24//1 == 20792648671840289374)
    area = 32*ball(q)/PI+4*PI*d["c"][-1]/B
    check(area.a*10**12//D == area.b*10**12//D == 6224080170559)
    loss = 2*PI-area
    print("Total loss in 1e-12 units", loss.a*10**12//D, loss.b*10**12//D+1)
    a, prev = 0, area
    print("Height in hundredths, loss in 1e-10 units, share in 1e-6 units")
    for b in (1, 5, 10, 20, 30, 40, 50, 60, 70, 100):
        now = cap(d, (pieces, area), b)
        y = 2*PI*(b-a)/100+now-prev
        v = y/loss
        check(y.a > 0 and (y.b-y.a)*10**13 < D)
        print(a, b, y.a*10**10//D, y.b*10**10//D+1, v.a*10**6//D, v.b*10**6//D+1)
        if b == 10:
            first = now
        if b == 50:
            mid = (2*PI*40/100+now-first)/loss
            check(6085*D < mid.a*10000 and mid.b*10000 < 6086*D)
        a, prev = b, now
    print("verified")


if __name__ == "__main__":
    d = load_data(sys.argv[1])
    with gzip.open(sys.argv[2]) as f:
        raw = f.read()
    check(sha256(raw).hexdigest() == "34203ded4d6948ffb1f7d63658695e6a38217942afba7cf1e22d339a9c457e5b")
    u = json.loads(raw)
    if len(sys.argv) > 3:
        check(sys.argv[3] == "--rebuild")
        with gzip.open("shifts.json.gz") as f:
            shifts = json.load(f)
        _, _, pairs = run(d, shifts, 5)
        rebuilt = [[controls(v) for v in halves(cubic(a,b))]
                   for a,b in zip(pairs[::2],pairs[1::2])]
        check(u == rebuilt)
        print("Control arrays rebuilt and matched")
    check_bands(d, u)
