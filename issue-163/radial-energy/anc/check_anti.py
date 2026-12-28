"""Check the extra integral of the conformal defect. Python 3.10+."""
from check_harmonic import *
from check_pole import PI_UPPER, PI_LOWER
import math

# Stereographic radii in units of 1e-12, on the 145 original knots.
HEIGHTS = read("heights")
CUT = 140
TAU = Q(37, 10**7)
CEILING = Q(6224440148, 10**9)
TARGET = Q(6224440147550, 10**12)

def allowance(k, l, u, v, B, q, scale, s, h0, h1):
    """Subtract an upper quadratic bound for the spherical defect."""
    if k >= CUT:
        return (0, 0, 0)
    x = h0 + (h1-h0)*l/q
    y = h0 + (h1-h0)*(l+1)/q
    a = x*(q*B)/u if u else s
    b = y*(q*B)/v
    t = (a+b)/2
    z = (a-b)/2
    # |sP-t'Q|^2 <= (1+e)|sP-tQ|^2 + (1+1/e) z^2 |Q|^2
    # for t' between the endpoints, since |t'-t|<=|z|.
    e = Q(1,1000)
    w = 4*TAU*scale/(1+x*x)**2
    A = w*(1+e)*s*s
    B0 = w*(1+e)*s*t
    C = w*((1+e)*t*t+(1+1/e)*z*z)
    return math.ceil(A)+1, math.floor(B0), math.ceil(C)+1

def correction_anti(data, records, params, harmonic):
    B, r = data["B"], data["r"]
    q, N, table = harmonic["q"], harmonic["N"], harmonic["table"]
    check((q,N)==(32,60))
    m, knots, dt = params["m"], params["knots"], params["dt"]
    check(m == 9 and len(knots) == len(r) == len(HEIGHTS) == 145)
    row(HEIGHTS,len(r))
    check(HEIGHTS[0]==0 and HEIGHTS[CUT]==HEIGHTS[-1]==10**12)
    check(all(j<k for j,k in zip(HEIGHTS[:CUT], HEIGHTS[1:CUT+1])))
    check(all(j==10**12 for j in HEIGHTS[CUT:]))
    for z in knots:
        row(z, 3*m)
    row(dt, m-1)
    check(all(not any(z) for z in knots[:3]))
    check(len(table) == q*(len(r)-1))
    for z in table:
        row(z, 8)
    check(all(not any(z) for z in table[:2*q]))
    scale = 3*q**3*S
    delta = 0
    for k, (x, y) in enumerate(zip(r, r[1:])):
        i = 2*k
        if k >= 2:
            check(min(data["pole"][i:i+2]) > 0)
        C = cubic(records[i], records[i+1], m, data, knots, i, dt)
        h0,h1 = (Q(t,10**12) for t in HEIGHTS[k:k+2])
        s = (h1-h0)*B/(y-x)
        for l in range(q):
            u = q*x+l*(y-x)
            v = u+(y-x)
            points = list(positions(u, q*B, N)) if k >= 2 else [(0, 0, 1, 0)]
            values = table[k*q+l]
            da,db,dc=allowance(k,l,u,v,B,q,scale,s,h0,h1)
            g = []
            for j in range(4):
                a, b, c, d = weights(q, l, j)
                H = [[a*w+b*t+c*h+d*z for w,t,h,z in line] for line in C]
                H[-6][-6] -= da
                H[-6][-5] += db
                H[-5][-6] += db
                H[-5][-5] -= dc
                g.append(score(H, points, *values[2*j:2*j+2]))
            delta += (v-u)*sum(((4-j)*u+(j+1)*v)*z for j,z in enumerate(g))
        if (k+1)%12==0:
            print("Intervals",k+1,flush=True)
    gain = Q(delta, 20*(q*B)**2*scale)
    boundary = sum(Q(knots[-1][j-1], B*(2*j+1)) for j in range(1,m))
    boundary += sum(Q(t, 2*B*(2*a+3)**3) for a,t in enumerate(dt))
    return gain+boundary, Q(knots[-1][m-1], B)

def verify_anti(data,base,c,records):
    q, p = correction_anti(data, records, read("tuned"), read("harmonic"))
    check(c+p>=0)
    raw=Q(area_floor(base+q,c+p),10**12)
    print("Lower action in units of 1e-12",int(raw*10**12))
    check(raw >= Q(6224439982601, 10**12))
    r=Q(data["r"][CUT],data["B"])
    check(r == Q(562846357230783,562949953421312))
    delta=Q(1919,10**5)
    check(0<delta<1 and 1-delta**2/2+delta**4/24<r<1)
    t=2*PI_LOWER*r*delta
    # Take 2*pi_low-4*delta for the lower bound on the inner length.
    check(0<t<CEILING and PI_UPPER**2*r+t<2*CEILING)
    E=(2*PI_LOWER-4*delta)**2/(CEILING-t)-2*PI_UPPER
    check(E > Q(27499788,10**9))
    print("Inner excess in units of 1e-9",int(E*10**9))
    value=raw+16*TAU*Q(27499788,10**9)/PI_UPPER**2
    print("Improved bound in units of 1e-12",int(value*10**12))
    check(min(value,CEILING) > TARGET + Q(6,10**13))
    print("Strict lower bound in units of 1e-12",int(TARGET*10**12))

if __name__=='__main__':
    data,shifts=load_base()
    verify_anti(data, *run(data, shifts, 9, int(sys.argv[1]) if len(sys.argv)>1 else 1))
