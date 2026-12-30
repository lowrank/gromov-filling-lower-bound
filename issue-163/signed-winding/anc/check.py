"""Integer replay of the upper bound for the specified quadratic tests."""
from pathlib import Path
from math import factorial, isqrt
from fractions import Fraction
from operator import mul
import json

ROOT = Path(__file__).resolve().parent
def read(name):
    return json.loads((ROOT / (name + '.json')).read_text())

def require(ok):
    if not ok:
        raise ArithmeticError('invalid certificate')

# Interval endpoints in units of 1/S.
S = 10**46
class I:
    __slots__ = 'l', 'u'
    def __init__(self, l, u=None):
        self.l, self.u = l, l if u is None else u
    def __neg__(self):
        return I(-self.u, -self.l)
    def __add__(self, y):
        return I(self.l+y.l,self.u+y.u) if isinstance(y,I) else I(self.l+y*S,self.u+y*S)
    __radd__ = __add__
    def __sub__(self, y):
        return self + (-y)
    def __rsub__(self, y):
        return y + (-self)
    def __mul__(self, y):
        if isinstance(y,int):
            return I(self.l*y, self.u*y) if y>=0 else I(self.u*y,self.l*y)
        p = (self.l*y.l,self.l*y.u,self.u*y.l,self.u*y.u)
        return I(min(p)//S, -((-max(p))//S))
    __rmul__ = __mul__
    def __truediv__(self, y):
        if isinstance(y,int):
            require(y>0)
            return I(self.l//y,-((-self.u)//y))
        require(y.l>0)
        return self*I(S*S//y.u,-((-S*S)//y.l))
    def root(self):
        require(self.u>=0)
        return I(isqrt(max(0,self.l*S)),isqrt(self.u*S)+1)
one = I(S)
def atan(d):
    x = sum(Fraction((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(40))
    y = x + Fraction(1,81*d**81)
    return I((S*x)//1,-((-S*y)//1))
pi = 16*atan(5)-4*atan(239)
N = 192
h = pi/(2*N)
M = 4*N

def trig(i, odd):
    x = i*h
    t = I(S)
    b = I(0)
    for j in range(75):
        if j%2==odd:
            b += (-1)**(j//2) * t
        t = t*x/(j+1)
    require(t.u<=1)
    return b+I(-1,1)

def trig_tables():
    c = [trig(i,0) for i in range(N+1)]
    # cos on a complete period, then sin by a shift.
    half = c + [-x for x in c[-2::-1]]
    C = half[:-1] + [-x for x in half[:-1]]
    require(len(C)==M and all(x.u-x.l<=5000 for x in C))
    return C, C[-N:]+C[:-N]
C, SN = trig_tables()

def convolution(a,b):
    # Exact signed convolution by packing nonnegative digits.
    L = min(len(a),len(b))*max(map(abs,a))*max(map(abs,b))
    if not L: return [0]*(len(a)+len(b)-1)
    w = max(1,(L.bit_length()+7)//8)
    def pack(x,s):
        return int.from_bytes(b''.join(max(0,s*t).to_bytes(w,'little') for t in x),'little')
    n=len(a)+len(b)-1
    def prod(s,t):
        u = (pack(a,s)*pack(b,t)).to_bytes(n*w,'little')
        return [int.from_bytes(u[i:i+w],'little') for i in range(0,n*w,w)]
    return [i+j-k-l for i,j,k,l in zip(prod(1,1),prod(-1,-1),prod(1,-1),prod(-1,1))]

def times(a,b):
    return convolution(a[:0:-1]+a,b[:0:-1]+b)[len(a)+len(b)-2:]

def plus(a,b):
    n=max(len(a),len(b))
    return [x+y for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]

def norm(a):
    return abs(a[0])+2*sum(map(abs,a[1:]))

def error(A,E,U,G):
    # Bound |(A+|sin|E)(U+|sin|G)/B^2-1| uniformly.
    ab=times(A,U)
    ab[0]-=B*B
    t=times(E,G)+[0,0]
    r=[2*t[0]-2*t[1]]+[2*t[k]-t[k-1]-t[k+1] for k in range(1,len(t)-1)]
    re=plus([4*x for x in ab],r)
    im=plus(times(A,G),times(E,U))
    e=norm(re)+4*norm(im)
    require(e*500000 < 4*B*B)
    require(sum(A[:0:-1])+sum(A)>0)
    return e

# For each zero-mean antiderivative order, fold all frequencies
# onto the same roots of unity before the dot products.
TC=[[C[(j*k)%M].l for k in range(M)] for j in range(N+1)]
TS=[[SN[(j*k)%M].l for k in range(M)] for j in range(N+1)]
def antiderivatives(U,G):
    coeffs = [(2*j,2*v,0) for j,v in enumerate(U) if j and v]
    coeffs += [(2*j+1,0,v-w) for j,(v,w) in enumerate(zip(G,G[1:]+[0])) if v!=w]
    require(len(coeffs)<9000)
    require(sum(abs(a)+abs(b) for _,a,b in coeffs)<10**21)
    ans=[]
    for r in range(1,4):
        aa=[0]*M
        bb=[0]*M
        for n,x,y in coeffs:
            a,b = ((-y,x),(-x,-y),(y,-x))[r-1]
            aa[n%M] += S*a//n**r
            bb[n%M] += S*b//n**r
        # dot products scaled by S^2. Each trig error <=5000/S.
        err=5000*10**21+40000
        ans.append([I(v//S-err,v//S+err+1) for v in
                    (sum(map(mul,aa,tc))+sum(map(mul,bb,ts)) for tc,ts in zip(TC,TS))])
    return ans

def moments(A,E,U,G,pole):
    e=error(A,E,U,G)
    f,g,k=antiderivatives(U,G)
    # 1/w <= (B-pole)*(U+sin G)*4/(4 B^2-e)
    factor=8*(B-pole)*one/(4*B*B-e)/pi
    for j in range(N):
        df=f[j+1]-f[j]
        dg=g[j+1]-g[j]
        dk=k[j+1]-k[j]
        m0=h*U[0]+df
        m1=h*U[0]/2+f[j+1]-dg/h
        m2=h*U[0]/3+f[j+1]-2*g[j+1]/h+2*dk/(h*h)
        require(m0.l>0 and m2.l>0)
        yield factor*m0,factor*m1,factor*m2

def profile(i):
    if i in (0,144):
        slopes=[one*(i//144)]*N
    else:
        row=data['deficits'][i-1]
        require(len(row)==N and all(type(v)==int and 0<=v<=10**13 for v in row))
        W=sum((C[j]-C[j+1])*v for j,v in enumerate(row))
        slopes=[one-((one*(B-R[i])*v/B)/W) for v in row]
        require(all(0<=v.l and v.u<=S for v in slopes))
    vals=[I(0)]
    for v in slopes[::-1]:
        vals.append(vals[-1]+h*v)
    return slopes,vals[::-1]

def main():
    global data,B,R
    data=read('trial')
    B,R,pole=data['B'],data['r'],data['pole']
    require(B==2**50 and len(R)==145 and R[0]==0 and R[-1]==B)
    require(all(type(x)==int and x<y for x,y in zip(R,R[1:])))
    require(len(pole)==288 and all(type(x)==int and 0<=x<B for x in pole))
    table=[read('poly_'+j) for j in 'AEUG']
    require(all(len(rows)==288 for rows in table))
    require(all(0<len(row)<=4096 and all(type(v)==int for v in row) for rows in table for row in rows))
    g,x=profile(0)
    total=I(0)
    for i in range(144):
        l,y=profile(i+1)
        a=b=I(0)
        for side in range(2):
            n=2*i+side
            z=y[0]-x[0]
            a += z*z*pole[n]/B
            for j,(m0,m1,m2) in enumerate(moments(*(col[n] for col in table),pole[n])):
                u=y[j]-x[j]
                v=h*(g[j]-l[j])
                a+=m0*u*u+2*m1*u*v+m2*v*v
                c,d=(g[j],l[j]) if side==0 else (l[j],g[j])
                b+=m0*(3*c*c+2*c*d+d*d)
        total+=4*pi*(a*b/24).root()
        g,x=l,y
        if i%24==23:
            print('Intervals',i+1,'upper endpoint in units of 1e-12',-((-total.u*10**12)//S),flush=True)
    require(total.u*100000<623545*S)
    print('Verified strict upper bound 6.23545 for the specified comparison.')
if __name__=="__main__":
    main()
