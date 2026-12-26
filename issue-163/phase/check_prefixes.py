"""Integer and rational checks for Crossings before the cut in circle fillings."""
from fractions import Fraction as F
from math import factorial

def trig(x, start, k):
    return sum((-1)**j*x**(2*j+start)/factorial(2*j+start) for j in range(k))

def atan(x, n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))

lo = F("3.141592653589793238462643383279")
hi = lo + F(1, 10**30)
assert lo < 16*atan(F(1,5),24) - 4*atan(F(1,239),9)
assert hi > 16*atan(F(1,5),25) - 4*atan(F(1,239),8)
assert hi**2/5 < 2*F(".99")

def J_lower(q):
    """Lower bound for J(1-q) for 0 <= q <= 1/5."""
    assert 0 <= q <= F(1,5)
    return (1-q) - trig(hi*q,1,9)/lo

def theta_upper(target):
    """Find dyadic x with x - sin(x) >= target, 0 < x < 1."""
    l,r = F(0),F(1)
    for _ in range(65):
        x=(l+r)/2
        if x-trig(x,1,5) >= target:
            r=x
        else:
            l=x
    assert r < 1 and r-trig(r,1,5) >= target
    return r

def test(A, beta, z, u):
    s=F(A)/(2*lo)
    assert F(".99") < s < 1
    beta,z,u = map(F, (beta,z,u))
    theta=theta_upper(hi*u*z)
    h=z+2*theta/lo
    p=beta+z
    assert 0 < u < 1
    assert p+h/u < F(1,5)
    assert s*(1+h/(1-u)) < 1
    gap0=J_lower(p)-s*(1-p+h/(1-u))**2
    gap1=J_lower(p+h/u)-s*(1-p-h/u)**2
    assert min(gap0,gap1) > 0, (beta, float(gap0),float(gap1))
    print(f"A <= {A}, beta <= {float(beta):.5g}, z > {float(z):.5g}, u={float(u):.6g}, certified gap > 10^(-",end="")
    power=0
    while F(1,10**power) >= min(gap0,gap1):
        power+=1
    print(f"{power})")

rows=[
    ("6.22441","0","3.9e-7",".04712"),
    ("6.22441",".025","2.3e-7",".05747"),
    ("6.22441",".05","8.5e-8",".06722"),
    ("6.22441",".08","4.4e-9",".07812"),
    ("6.22441",".09","1.9e-10",".08157"),
    ("6.22441",".0952","1e-16",".08333"),
    ("6.24",".05","2.4e-8",".06108"),
    ("6.25","0","9.5e-8",".0356"),
    ("6.26",".025","1.4e-8",".04083"),
    ("6.27","0","9.8e-9",".02260"),
    ("6.28",".01","1e-10",".01594"),
]
for row in rows:
    test(*row)

assert 2*lo*F("6.224408145006")*F("3.9e-7") > F("1.52e-5")
for length,uncovered in [("1",".095248"),(".999",".08467"),(".996",".03693")]:
    b,p=F(length),F(uncovered)
    assert b**2*J_lower(p)>F("6.22441")/(2*lo)*(1-p)**2
    print(f"A <= 6.22441, length >= {length} pi: uncovered fraction > {uncovered}")
print("All rational checks passed.")
