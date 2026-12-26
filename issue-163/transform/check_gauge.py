"""Exact polynomial checks for the integrated signs and constants in gauge.tex.

Each test uses a finite family h_k(z,theta)=H_k(z) exp(i n theta).
Integration in theta is normalized.  The coframe on the cylinder is
(d theta,dz).  These examples check the differential and determinant
identities, without assuming the angular Lipschitz bounds needed for the
area comparisons.  Only the Python standard library is required.
"""
from fractions import Fraction as F
from collections import defaultdict

def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

class Polynomial(dict):
    def __init__(self,x=0,imag=0,power=0):
        if isinstance(x,dict):
            super().__init__({k:v for k,v in x.items() if v!=(0,0)})
        else:
            super().__init__({power:(F(x),F(imag))} if x or imag else {})
    def __add__(self,other):
        x=Polynomial(other)
        for k,v in self.items():
            x[k]=plus(v,x.get(k,(0,0)))
        return Polynomial(x)
    __radd__=__add__
    def __neg__(self):
        return Polynomial({k:(-a,-b) for k,(a,b) in self.items()})
    def __sub__(self,other):
        return self+(-other)
    def __rsub__(self,other):
        return other+(-self)
    def __mul__(self,other):
        x=defaultdict(lambda:(0,0))
        for k,v in self.items():
            for j,w in Polynomial(other).items():
                x[j+k]=plus(x[j+k],mul(v,w))
        return Polynomial(x)
    __rmul__=__mul__
    def bar(self):
        return Polynomial({k:(a,-b) for k,(a,b) in self.items()})
    def diff(self):
        return Polynomial({k-1:(k*a,k*b) for k,(a,b) in self.items()})
    def integral(self,index=0):
        assert all(k>=0 for k in self)
        return sum(v[index]/(k+1) for k,v in self.items())

def form(x,y):
    return (Polynomial(x),Polynomial(y))
def scaled(x,a):
    return form(x*a[0],x*a[1])
def bar(a):
    return form(a[0].bar(),a[1].bar())
def wedge(a,b):
    return a[0]*b[1]-a[1]*b[0]
def add(*args):
    return form(*map(sum,zip(*args)))
def det(a):
    return wedge(bar(a),a)*(-F(1,2)*i)
def square(x):
    return x*x.bar()

z=Polynomial(1,0,1)
inv=Polynomial(1,0,-1)
i=Polynomial(0,1)
a=form(i*(inv-z)*F(1,4),inv*F(1,4))
b=form((inv+z)*F(1,2),0)
w=(inv*inv-1)*F(1,16)
assert det(a)==-w
assert -b[0].diff()==8*w
assert -a[0].diff()==2*i*wedge(b,a)

def test(n,seed):
    h=defaultdict(Polynomial)
    for k in range(3,18,2):
        h[k]=z*(1-z)*(Polynomial(seed-k,k*seed+1)+z*Polynomial(k+seed,k-3))
    eta={}
    for k in range(3,20,2):
        eta[k]=add(form(i*n*h[k],h[k].diff()),scaled(i*k*h[k],b),
                   scaled((k+2)*h[k+2],a),scaled(-(k-2)*h[k-2],bar(a)))
    diag=9*(w*square(h[3])).integral()
    covariance=sum(wedge(a,add(scaled(h[k].bar(),eta[k+2]),
                                  scaled(h[k+2],bar(eta[k])))).integral(1)
                   for k in range(3,18,2))
    assert diag==-F(3,2)*covariance
    assert diag==sum(k*det(v).integral() for k,v in eta.items())
    for k in range(5,18,2):
        direct=det(eta[k]).integral()
        squares=(w*((k-2)**2*square(h[k-2])+4*k*square(h[k])
                     -(k+2)**2*square(h[k+2]))).integral()
        cross=(h[k]*((k-2)*wedge(a,bar(eta[k-2]))
                      -(k+2)*wedge(bar(a),bar(eta[k+2])))).integral(1)
        assert direct==squares+cross
    return diag
if __name__=="__main__":
    for n,s in [(-5,3),(0,-4),(7,8)]:
        print("angular index",n,"integrated third harmonic",test(n,s))
    print("exact identities verified for the three test families")
