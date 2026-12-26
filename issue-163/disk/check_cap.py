"""Exact scalar and moving-evaluation checks in cap.tex. Python standard library."""
from fractions import Fraction as F

def check(condition):
    if not condition:
        raise ValueError("failed comparison")

def angular():
    # 3.14 < pi < 22/7 suffices for both discriminants.
    c = F(552, 1000)
    check(c*c * F(314, 100)**2 > 3)
    check(c*c < F(3,10)*F(21,20))
    b = F(317,1000)
    check(F(7,20)-F(7,240)*F(22,21)**2 >= b)
    check(c*c < 4*F(3,10)*b)

def estimates():
    r, l, a2 = F(1,8), 10, F(9,100)
    cuts = [0,5,7,9,11,12]
    for left, right, m, f in zip(cuts, cuts[1:], [186,229,277,326,352], [9,16,27,45,56]):
        k = F(right,36)
        M2 = (k*k+r*r-2*k*k*r*r)/(1-k*k*r*r)
        A = (k*k+r*r)/((1-k*k)*(1-r*r))
        M, Phi = F(m,1000), F(f,1000)
        check(M2 <= M*M and 0 <= A*(A-M2) <= Phi*Phi)
        check(l*Phi < 1 and l*r > 1)
        D = l*max(F(left,36),r)/(1+l*Phi)-1
        T = l*M/(1-l*Phi)-1
        slack = D - 2*a2*T/(2-a2*T)
        check(T <= 7 and slack > F(1,50))
        print(f"36k in [{left},{right}], exact slack at least {slack}")

def change():
    # In the angular scalar identity factor out 1/(1-k^2).
    # Each resulting polynomial has degree at most four in each variable.
    for Q in range(5):
        for k in range(5):
            v, d = Q-k, 1-k*Q
            check((1-Q*Q)*(1-k*k) == d*d-v*v)
            check(Q*(1-k*k)**2 == k*(d*d+v*v)+(1+k*k)*v*d)

if __name__=="__main__":
    angular()
    estimates()
    change()
    print("All comparisons passed.")
