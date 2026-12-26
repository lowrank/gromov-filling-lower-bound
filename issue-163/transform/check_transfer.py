"""Exact scalar and differential checks for transfer.tex, standard library only.
The polynomial tests use a common angular factor exp(i n theta). The programs
do not check the geometric arguments or the hypotheses on a general filling.
"""
from fractions import Fraction as F
from collections import defaultdict
from check_gauge import Polynomial as Poly, i, z, a, b, w, det, square
from check_gauge import form, wedge, scaled, add, bar

def machin(x, n):
    return sum(F((-1)**j, (2*j+1)*x**(2*j+1)) for j in range(n))
lo, hi = F("3.14159265"), F("3.14159266")
assert lo < 16*machin(5, 8)-4*machin(239, 5)
assert hi > 16*machin(5, 9)-4*machin(239, 6)
assert 1-4*(6-hi)/(hi*(2+hi)) < F(".293")
assert 4/lo-1 < 1-4*(6-lo)/(lo*(2+lo))
assert F(3,4)*(1-2/lo)-F(7,64)*2/lo > F(1,5)

# The palindromic sextics in the sharp disk calculation.
def sextic(p,sign):
    if sign==1:
        row=[p**3+8*p*p-12*p-48,2*p**3+13*p*p-36*p-108,
             4*p**3+26*p*p-72*p-216,2*p**3+50*p*p-144*p-216]
        row=[v/(2+p)**2 for v in row]
    else:
        row=[4-p,5-2*p,10-4*p,10-2*p]
    return row+row[-2::-1]

def verify_factorization(p,sign):
    # Both sides have degree <=10 in s and, after clearing (p+2)^2,
    # degree <=3 in p. The value checks are polynomial identities.
    c=(12-2*p)/(2+p) if sign==1 else F(2)
    for x in map(F,range(1,12)):
        u=1+x*x
        A=u+sign*c*x**3
        B=c*x*x+sign*x**3*u
        da=2*x+3*sign*c*x*x
        db=2*c*x+sign*(3*x*x+5*x**4)
        H=sign*(p*x*(A*A+B*B)-(A*db-da*B)*u*u)/x
        assert H==(1-x)**2*u*sum(t*x**j for j,t in enumerate(sextic(p,sign)))
for p in map(F,range(1,5)):
    for sign in [1,-1]:
        verify_factorization(p,sign)
assert lo**3+8*lo**2-12*hi-48>0
assert 2*hi**3+13*hi**2-36*lo-108<0
assert 4*hi**3+26*hi**2-72*lo-216<0
assert 2*hi**3+50*hi**2-144*lo-216<0
assert sum(sextic(lo,-1))<0
assert 66-21*hi>0 and 12*(4-hi)+2*(5-2*hi)>0
assert 2*(hi**3+8*hi**2-12*lo-48+2*hi**3+13*hi**2-36*lo-108)<0

def rows(ls,ms):
    l,m=defaultdict(F,ls),defaultdict(F,ms)
    out={}
    def B(k):
        return k*l[k+2]-(k+2)*l[k] if k>=3 else F(0)
    def P(k):
        return B(k)-m[k]
    def Q(k):
        return B(k)+m[k]
    for k in [3,5,7]:
        d=(9-3*l[3] if k==3 else 0)+k*(m[k]-m[k-2])
        d+=P(k)**2/(4*(1-l[k+2]))+Q(k-2)**2/(4*(1+l[k-2]))
        r=P(k)**2/(2*(1-l[k+2]**2))+Q(k-2)**2/(2*(1-l[k-2]**2))
        c=abs(P(k)*Q(k+2))/(1-l[k+2]**2)
        out[k]=(d,r-d,c)
    return out

fifth=({3:F(1,2)},{3:-F(5,2)})
ratio=({3:F(4,5)},{3:F(-4)})
seventh=({3:F(16,25),5:F(3,10)},{3:-F(13,4),5:-F(9,2)})
assert rows(*fifth)=={3:(0,0,0),5:(F(50,3),0,0),7:(0,0,0)}
assert rows(*ratio)=={3:(-F(27,5),F(27,5),0),5:(F(260,9),60,0),7:(0,0,0)}
L=(F(27,5)-F(260,9)*F(9,64))/9
assert L>0 and (F(27,5)+60*F(9,64))*(F(".293")/3)**2 < 2*L/(2+L)
bounds={3:("-2.347","2.85","6.9"),5:("-.114","29.1","0"),7:("40","0","0")}
for k,row in rows(*seventh).items():
    assert all(t<=F(v) for t,v in zip(row,bounds[k]))
    print("Mode",k,"exact coefficients", *row)
L=F(".26")
assert F("2.347")-F(1,200)>=9*L and F(".114")>=F(1,10)
assert F("2.85")/100+F("29.1")*F(2,25)**2-2*L/(2+L)<-F(".015")
assert F(".69")**2<8*4*F(".015")
assert F("2.52")/100<2*L/(2+L)
D=2*lo-F("6.22441")
assert D>F(".058775") and D*F(3,2)>F(".08816")
assert D*F(49,48)*(1+F(3,500)+F(1,1800))>F(".06039")

def verify_primitive(n,seed,ls,ms):
    # Differentiate both terms of the primitive and compare the density as
    # a Laurent polynomial in height before integrating over the surface.
    h=defaultdict(Poly)
    for k in range(3,12,2):
        h[k]=z*(1-z)*(Poly(k-seed,k+seed)+z*Poly(2*k+seed,1-k))
    eta={}
    for k in range(3,10,2):
        eta[k]=add(form(i*n*h[k],h[k].diff()),scaled(i*k*h[k],b),
                   scaled((k+2)*h[k+2],a),scaled(-(k-2)*h[k-2],bar(a)))
    left,right=Poly(),Poly()
    for k in (3,5):
        l,m=ls.get(k,0),ms.get(k,0)
        left-= (h[k].bar()*(l*eta[k][0]+m*a[0]*h[k+2])).diff()
        B=k*ls.get(k+2,0)-(k+2)*l
        right+=2*i*l*det(eta[k])
        right+=2*i*w*m*((k+2)*square(h[k+2])-k*square(h[k]))
        right+=(B-m)*h[k].bar()*wedge(a,eta[k+2])
        right+=(B+m)*h[k+2].bar()*wedge(bar(a),eta[k])
    right-=6*i*w*ls[3]*square(h[3])
    diff=left-right
    assert diff==diff.bar() and left.integral(1)==0
for choice in [fifth,ratio,seventh,({3:F(-2,7),5:F(1,3)},{3:F(4),5:F(-1)})]:
    for data in [(-7,3),(0,9),(5,-1)]:
        verify_primitive(*data,*choice)
print("Sharp disk, transfer bounds, thresholds and 12 differential tests passed.")

B=F(".293")
assert (1+B**2)/(1-B**2)**2 < F(13,10)
assert F(3,5)*B**2+60*F(2,25)**2 < F(6,13)
coef=F(260,9)*F(2,25)**2*F(13,10)
assert coef==F(2704,11250)
assert D/coef>F(".2445")
assert F(".08816")/(F(13,10)*F(2,5)**2)>F(".4238")
assert F(".06039")/(F(13,10)*F(2,5)**2)>F(".2903")
print("Three area requirements verified.")
