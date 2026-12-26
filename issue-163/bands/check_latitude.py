"""Reproduce the 8/25 latitude proof. Requires python-flint 0.9.0.
All scalar and polynomial comparisons are strict interval comparisons.
"""
from flint import arb, arb_mat, arb_poly, ctx
from fractions import Fraction as F
ctx.prec = 384
N, L, M = 36, 256, 24
A = arb(9)/40
K, STEPS = F(17,33), 3456
def ball(q):
    return arb(q.numerator)/q.denominator

CIRCLES = [(K, F(-3837833,1000000)), (F(31,50), F(2251003,100000)),
           (F(17,25), F(-805793,50000))]
COEFFS = [F(28884,625), F(-1825129,500), 150344, -3038355, 26045110, 0,
          -1077147000, 3758486000]
RINGS = [(ball(r),ball(c)) for r,c in CIRCLES]
PERIODS = list(map(ball,COEFFS))

def require(b, info):
    if not b:
        raise ArithmeticError(info)

def third():
    # s=sqrt(k), B=sqrt(561)/25. Both interpolation endpoints.
    b = arb(561).sqrt()/25
    for j in range(7200):
        s = arb(2*j+1,1)/20000
        c = arb.pi()/(2*b*(1+s*s))
        t = c*s*s
        h = t.sinc()/t.cos()
        for d in (1,-1):
            m = (h+d*s/c)/(1+d*c*h*s**3)
            require(abs(m-1)<A, (s,m))
    print("Third harmonic strictly below 9/40 on 7200 intervals")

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
    for j in range(N+M+7):
        beta.append(beta[-1]*(2*j+2)/(2*j+5))
    co = [arb(1)]
    for i in range(1,M):
        co.append(co[-1]*k*k*(2*i-3)/(2*i))
    mult = arb_poly(co[::-1])*arb_poly(beta)
    return [mult[M-1+j] for j in range(N+7)]

def positive(H, k, name):
    # det(tI+H) has positive coefficients, so H has no nonpositive eigenvalue.
    p = (-H).charpoly().coeffs()
    require(len(p)==H.nrows()+1 and all(x>0 for x in p), (name,k))

def check_node(k):
    v = 1-k*k
    kp = powers(k,2*N+9)
    circles = [(powers(r,2*N),[l*z for z in circle(k,r)]) for r,l in RINGS]
    beta = betas(k)
    co = [PERIODS[j]*kp[2*j+3] for j in range(8)]
    H, L0, R = (arb_mat(N,N) for _ in range(3))
    for i in range(N):
        for j in range(i+1):
            a = kp[i+j]
            p = v*v*a
            t = sum(e[i+j]*w[i-j] for e,w in circles)
            t += a*sum(co[d]*beta[i+d]*beta[j+d] for d in range(8))
            b = v-arb(7)/2000 if i==j else arb(0)
            H[i,j]=H[j,i]=b+t-2*p
            L0[i,j]=L0[j,i]=b+t
            R[i,j]=R[j,i]=b-t
    positive(H,k,"one")
    # L0 = H + 2 u u^t is positive. Eliminate L0 from the pair.
    u = arb_mat(N,1,[v*kp[i] for i in range(N)])
    a = (u.transpose()*L0.solve(u))[0,0]
    positive(R+((2-4*a)/(A*A))*(u*u.transpose()),k,"Schur complement")

def node(i):
    check_node(ball(i*K/STEPS))
    return i

def analytic_bounds():
    v = 1-K*K
    p,q,r = F(6,5),F(9,5),F(32,5)
    require(p*p>1/v and q*q>(1+K*K)/v**3 and
            r*r>4*(1+4*K*K+K**4)/v**5, "geometric derivatives")
    require(4*p*p+8*p*q+2*(q*q+p*r)<45, "evaluation")
    h,H = F(61,100),F(8,5)
    y,Y = F(27,10),11
    require(h*h>K*K/v and H*H>1/v**3 and
            q+h*p<y and r+2*h*q+H*p<Y, "integral derivatives")
    W = second = F(0)
    beta = F(2,3)
    for d,c in enumerate(COEFFS):
        m = 2*d+3
        w = abs(c)*K**m*beta**2
        W += w
        second += w*(m*(m-1)*p*p/K**2+4*m*p*y/K+2*(y*y+p*Y))
        beta *= F(2*d+2,2*d+5)
    require(W<396 and second<455000,"integral sums")
    def omitted(t):
        return 2*t**N + t**(2*N)
    trunc = (51+W)*omitted(K)/v
    eta = K**(2*M)/v
    tail = W*(2*eta+eta**2)/v
    corr = first = smooth = F(0)
    for t,c in CIRCLES:
        a = abs(c)/(1-t*t)
        trunc += a*(t+K)*(1+t*K)*omitted(t)
        corr += a*t/(8*(L-1)**2)
        if t==K:
            first += a*(1+t*K+(t+K)*t)
        else:
            smooth += a*((1+t*K)/(t-K)+2*t+(t+K)*t*t/(1-t*K))
    require(trunc<F(1,10000) and corr<F(1,10000) and tail<F(1,10**9),
            ("series",float(trunc),float(corr),float(tail)))
    require(first<10 and smooth<850,"circle derivatives")
    require(2+51*45+455000+850<460000, "total second derivative")
    step = K/STEPS
    err = 460000*step**2/8+5*step
    require(err<F(11,5000) and F(7,2000)-trunc-corr-tail-err>F(1,1000),
            "total lower bound")
    print("Series and interpolation bounds verified")

if __name__=="__main__":
    analytic_bounds()
    third()
    from multiprocessing import Pool
    with Pool(4) as pool:
        for i in pool.imap(node,range(STEPS+1),chunksize=8):
            if i%250==0:
                print("Verified node",i,flush=True)
    print("Verified both matrix lower bounds at",STEPS+1,"nodes")
