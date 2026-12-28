"""Integer replay including the fifth moment. Run python3 -B check_fifth.py 4."""
from check_harmonic import *
from check_pole import PI_UPPER, PI_LOWER
from check_anti import HEIGHTS, CUT, TAU, allowance

CEILING = Q(6224450, 10**6)
TARGET = Q(6224444164378, 10**12)


def fifth_controls(scale):
    # Tuple (i, delta lambda, delta mu, nu) in units of 10^-14.
    factor, rem = divmod(scale, 10**14)
    check(rem == 0)
    out = {}
    for z in read("fifth"):
        row(z, 4)
        i = z[0]
        check(i not in out and 102*128 <= i < 140*128)
        out[i] = tuple(t*factor for t in z[1:])
    check(len(out) == 4804)
    return out


def score5(H, u, B, N, lam, mu, dl, dm, nu):
    # Scale the angular profile to first coefficient s, retaining Z and Z5.
    n = len(H)-6
    check(n == 18)
    s = Q(u,B)
    check(0 < s < 1)
    R, a = (1/s-s)/3, s**2/9
    check(a+R <= 1)
    h = (1-s*s)/R**2
    z0, z1, z2 = [round(nu*t) for t in (-2*s**4/15-h*a*a, 3*s*s+2*h*a, -h)]
    lam += dl
    mu += dm
    for i, j, z in ((9, n, lam), (n+1, n+2, -3*lam),
                    (9, n+2, mu), (0, n+4, mu),
                    (n+2, n+3, -3*mu), (n+4, n+5, 3*mu),
                    (10, n, nu), (n, n+1, -z0), (n+1, n+2, -z1),
                    (n+2, n+3, -z2), (n+4, n+5, z2)):
        H[i][j] += z
        H[j][i] += z
    # Absorb the error of rounding the three central polynomial coefficients.
    H[n][n] -= 3
    H[n+1][n+1] -= 3
    M = [[-x for x in line] for line in upper_schur(H,n)]

    # Minus half the Laplacian of the central Hermitian form.
    def K(i,j):
        return -M[i+2][j+2]-M[i+4][j+4]
    check(min(K(0,0),K(1,1)) >= 0)
    check(K(0,0)*K(1,1) >= (abs(K(0,1))+6*abs(nu)/R)**2)

    # Quadratic Bernstein controls along the edges of the outer polygon.
    def interval(p,q):
        x,y,d = p
        X,Y,D = q
        w = 2*d*D
        xx, yy, xy = 2*x*X, 2*y*Y, x*Y+y*X
        U, V = x*D+X*d, y*D+Y*d
        def at(i,j):
            return (w*M[i][j]+U*(M[i+2][j]+M[i][j+2])
                    +xx*M[i+2][j+2]+yy*M[i+4][j+4])
        a, b, c = at(0,0), at(0,1), at(1,1)
        h = V*(M[0][5]-M[4][1])+xy*(M[2][5]-M[4][3])
        check(min(a,c)>0 and a*c>=h*h)
        t = isqrt(a*c-h*h)
        return -((t-b)//w), (b+t)//w

    z = list(vertices(u,B,N))
    v = z[::2]+z[1::2][::-1]

    def reflect(p):
        x,y,d = p
        return x,-y,d

    intervals = [interval(p,p) for p in v]
    intervals.extend(interval(p,q) for p,q in
                     zip([reflect(v[0])]+v,v+[reflect(v[-1])]))
    g = min(b for a,b in intervals)
    check(g >= max(a for a,b in intervals))
    return g


def correction_fifth(data, records, params, harmonic):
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
    fifth = fifth_controls(scale)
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
                key = 4*(k*q+l)+j
                lm = values[2*j:2*j+2]
                if key in fifth:
                    g.append(score5(H, u, q*B, N, *lm, *fifth.pop(key)))
                else:
                    g.append(score(H, points, *lm))
            delta += (v-u)*sum(((4-j)*u+(j+1)*v)*z for j,z in enumerate(g))
        if (k+1)%12==0:
            print("Intervals",k+1,flush=True)
    check(not fifth)
    gain = Q(delta, 20*(q*B)**2*scale)
    boundary = sum(Q(knots[-1][j-1], B*(2*j+1)) for j in range(1,m))
    boundary += sum(Q(t, 2*B*(2*a+3)**3) for a,t in enumerate(dt))
    return gain+boundary, Q(knots[-1][m-1], B)

def verify_fifth(data,base,c,records):
    q, p = correction_fifth(data, records, read("tuned"), read("harmonic"))
    check(c+p>=0)
    raw=Q(area_floor(base+q,c+p),10**12)
    print("Lower action in units of 1e-12",int(raw*10**12))
    check(raw >= Q(6224443999490, 10**12))
    r=Q(data["r"][CUT],data["B"])
    check(r == Q(562846357230783,562949953421312))
    delta=Q(1919,10**5)
    check(0<delta<1 and 1-delta**2/2+delta**4/24<r<1)
    t=2*PI_LOWER*r*delta
    # Take 2*pi_low-4*delta for the lower bound on the inner length.
    check(0<t<CEILING and PI_UPPER**2*r+t<2*CEILING)
    E=(2*PI_LOWER-4*delta)**2/(CEILING-t)-2*PI_UPPER
    check(E > Q(27489600,10**9))
    print("Inner excess in units of 1e-9",int(E*10**9))
    value=raw+16*TAU*Q(27489600,10**9)/PI_UPPER**2
    print("Improved bound in units of 1e-12",int(value*10**12))
    check(min(value,CEILING) > TARGET + Q(5,10**13))
    print("Strict lower bound in units of 1e-12",int(TARGET*10**12))

if __name__=='__main__':
    data,shifts=load_base()
    verify_fifth(data, *run(data, shifts, 9, int(sys.argv[1]) if len(sys.argv)>1 else 1))
