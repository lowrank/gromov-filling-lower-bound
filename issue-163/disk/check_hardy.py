"""Reproduce the two-thirds cap proof. Requires python-flint 0.9.0.
All scalar and polynomial comparisons are strict interval comparisons.
"""
from flint import arb, arb_mat, arb_poly, ctx
from fractions import Fraction as F
ctx.prec = 384
N, L, M = 28, 160, 24
A = arb(2)/9
RINGS = [(arb(1)/2, arb(883)/100), (arb(5)/8, -arb(542)/100)]
PERIODS = [arb(214)/5, arb(-2430), arb(28800)]

def require(b, info):
    if not b:
        raise ArithmeticError(info)

def third():
    # s=sqrt(k), B=2 sqrt(2)/3. Both interpolation endpoints.
    b = arb(8).sqrt()/3
    for j in range(7100):
        s = arb(2*j+1,1)/20000
        c = arb.pi()/(2*b*(1+s*s))
        t = c*s*s
        h = t.sinc()/t.cos()
        for d in (1,-1):
            m = (h+d*s/c)/(1+d*c*h*s**3)
            require(abs(m-1)<A, (s,m))
    print("Third harmonic strictly below 2/9 on 7100 intervals")

def powers(x, n):
    r = [arb(1)]
    for j in range(n-1):
        r.append(x*r[-1])
    return r

def circle(k, r):
    a, b = k/r, k*r
    def root(z):
        # Coefficients of (1-zt)^(1/2)
        f = [arb(1)]
        for j in range(1,L+N):
            f.append(f[-1]*z*(2*j-3)/(2*j))
        return arb_poly(f)
    f = (root(a)*root(b)).coeffs()
    f += [arb(0)]*(L+N-len(f))
    prod = arb_poly(f[:L][::-1])*arb_poly(f[:L+N])
    return [r*prod[L-1+j] for j in range(N)]

def betas(k):
    # b_j(k) up to, but excluding, the term of degree 2M.
    beta = [arb(2)/3]
    for j in range(N+M+2):
        beta.append(beta[-1]*(2*j+2)/(2*j+5))
    co = [arb(1)]
    for i in range(1,M):
        co.append(co[-1]*k*k*(2*i-3)/(2*i))
    mult = arb_poly(co[::-1])*arb_poly(beta)
    return [mult[M-1+j] for j in range(N+2)]

def positive(H, k, name):
    # det(tI+H) has positive coefficients, so H has no nonpositive eigenvalue.
    p = (-H).charpoly().coeffs()
    require(len(p)==H.nrows()+1 and all(x>0 for x in p), (name,k))

def check_node(k):
    v = 1-k*k
    kp = powers(k,2*N+9)
    circles = [(powers(r,2*N),[l*z for z in circle(k,r)]) for r,l in RINGS]
    beta = betas(k)
    co = [PERIODS[j]*kp[2*j+3] for j in range(3)]
    H, C = arb_mat(N,N), arb_mat(2*N,2*N)
    for i in range(N):
        for j in range(i+1):
            a = kp[i+j]
            p = v*v*a
            t = sum(e[i+j]*w[i-j] for e,w in circles)
            t += a*sum(co[d]*beta[i+d]*beta[j+d] for d in range(3))
            b = v-arb(1)/250 if i==j else arb(0)
            H[i,j]=H[j,i]=b+t-2*p
            C[i,j]=C[j,i]=b+t
            C[i+N,j+N]=C[j+N,i+N]=b-t+2*p/(A*A)
            C[i,j+N]=C[j+N,i]=C[j,i+N]=C[i+N,j]=-2*p/A
    positive(H,k,"one")
    positive(C,k,"pair")


def analytic_bounds():
    # Section 6. All errors are measured after multiplication by 1-k^2.
    W = sum(c * b*b / 2**(2*d+3)
            for d,(c,b) in enumerate(zip([F(214,5),2430,28800],
                                           [F(2,3),F(4,15),F(16,105)])))
    require(W<14, "period coefficients")
    def omitted(t):
        return 2*t**N+t**(2*N)
    trunc = (51+14)*F(4,3)*omitted(F(1,2))
    corr = first = second = F(0)
    for r,c in [(F(1,2),F(883,100)),(F(5,8),F(271,50))]:
        u = c/(1-r*r)
        trunc += u*(r+F(1,2))*(1+r/2)*omitted(r)
        corr += u*r/(8*(L-1)**2)
        first += u*(1+r/2+(r+F(1,2))*r)
        second += u*(128*(1+r/2)+2*r+(r+F(1,2))*r*r/(1-r/2))
    tail = F(4,3)*W*(F(4,4**M)+F(4,4**(2*M)))
    require(trunc < F(1,10000) and corr < F(1,10000) and
            tail < F(1,10**10), "series")
    require(first < 40 and second < 4000, "circle interpolation")
    p,q,r = F(6,5),F(7,4),6
    require(4*p*p+8*p*q+2*(q*q+p*r)<44, "projection interpolation")
    require(W*(168*p*p+56*p*F(5,2)+2*(F(25,4)+10*p)) < 6300,
            "period interpolation")
    err = max(F(13000,8*1024**2), F(8600,8*8192**2)+F(40,2*8192))
    require(err<F(1,400) and F(1,250)-err-trunc-corr-tail>F(1,1000),
            "total lower bound")

    # Section 7. Positive terms in the series for log((1+x)/(1-x)).
    def log_lower(x,n):
        return 2*sum(x**(2*j+1)/(2*j+1) for j in range(n))
    require(log_lower(F(361,439),18)>F(2326,1000) and
            F(624,100)**2<39 and
            8-12*F(624,2000)+4*F(39,400)-2*F(2326,1000)<0,
            "first radial obstruction")
    require(log_lower(F(1,3),2)>F(69,100) and
            F(7,2)-F(6,32)+F(5,2048)-5*F(69,100)<0 and
            F(2047,2048)**2>=1-F(1,1024), "second radial obstruction")
    print("Tail, interpolation and radial comparisons passed")


if __name__=="__main__":
    analytic_bounds()
    third()
    grid = [arb(i)/1024 for i in range(504)]
    grid.extend(arb(i)/8192 for i in range(4032,4097))
    for i,k in enumerate(grid):
        check_node(k)
        if i%100==0:
            print("Checked node",i,flush=True)
    print("Verified both matrix lower bounds at",len(grid),"nodes")
