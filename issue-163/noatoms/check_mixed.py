"""Rational upper sums and comparisons for mixed.pdf. Run next to check_angular.py."""

from fractions import Fraction as Q
from math import factorial
from check_angular import pi_bounds, require, sine

P, R = Q(314159265358, 10**11), Q(31415926536, 10**10)
area = Q("6.231422973")
N = 4096
SCALE = 10**12


def ceil_scaled(x):
    return -((-x.numerator * SCALE) // x.denominator)


def affine_integrals(k, x):
    # Round individual nonnegative upper bounds upwards before summing.
    a = Q(21, 25)
    bsum = dsum = 0
    for j in range(N):
        lo, hi = a*j/N, a*(j+1)/N
        h = R/2 * hi**(2*k-2) / (1+hi**2)
        t = P*x*lo**(2*k) / (2*(1-lo**4))
        u = R*x*hi**(2*k) / (2*(1-hi**4))
        bsum += ceil_scaled(h / (1+t)**2)
        dsum += ceil_scaled(x*h*u / (1+t)**2)
    tail = 0
    for j in range(N):
        lo, hi = a+(1-a)*j/N, a+(1-a)*(j+1)/N
        tail += ceil_scaled(hi**(2*k-2)*(1-lo**2)/(1+lo**(2*k)))
    return a*bsum/(SCALE*N), (a*dsum+(1-a)*tail)/(SCALE*N)


def support_line(A, b):
    # 1 - sin(pi y)/(pi y) increases for 0 <= y <= 1.
    # At the left endpoint replace pi by P and use alternating terms.
    for j in range(N):
        z = P*j/N
        lower = sum((-1)**(i+1)*z**(2*i)/factorial(2*i+1) for i in range(1, 5))
        require(lower >= A*Q(j+1, N)-b, f"support line, interval {j}")


def coupled(k, x, B, D, A, b, p):
    x, B, D, A, b = map(Q, (x, B, D, A, b))
    bmax, dmax = affine_integrals(k, x)
    require(bmax <= B and dmax <= D, f"affine integrals at k={k}")
    support_line(A, b)
    d = 1-area/(2*P)   # strict lower bound on the deficit
    gap = d*(1-p) - (B/A*(p*p-d*(1-p)**2+b*p)+D*p)
    require(gap > Q(1, 100000), f"coupled comparison at k={k}")
    print(f"OK  k = {k}, B <= {B}, D <= {D}, support line and p > {p}")


def grid(k, p):
    # c <= area/(2 P). Bound sin(alpha*p)/sin(alpha) from above.
    a, z = P/(2*k), R/(2*k)
    upper = sine(z*p)[1] / sine(a)[0]
    require(upper + area/(2*P)*(1-p) < 1, f"grid comparison at k={k}")
    print(f"OK  k = {k}, p > {p}")


def main():
    lo, hi = pi_bounds()
    require(P < lo < hi < R, "pi enclosure")
    require(Q(21, 25)**4 < Q(1, 2), "inner interval")
    coupled(2, ".22", ".19", ".016", ".69", ".075", Q(1, 8))
    coupled(3, ".32", ".0722", ".01262", ".946", ".143", Q(3, 16))
    p = Q(1, 8)
    ratio = Q(".19") / Q(".69")
    d = (ratio*(p*p+Q(".075")*p)+Q(".016")*p) / (1-p+ratio*(1-p)**2)
    require(d == Q(4904, 599375) and 2*P*(1-d) > Q("6.231777189"),
            "conditional area bound")
    print("OK  p <= 1/8 implies C >= 1188942 pi / 599375 > 6.231777189")
    for k, p in enumerate([250, 363, 482, 607, 735, 867], start=4):
        grid(k, Q(p, 1000))
    z = R/20
    cos_lower = sum((-1)**j*z**(2*j)/factorial(2*j) for j in range(6))
    require(P/20*cos_lower / sine(z)[1] > area/(2*P), "order comparison")
    print("OK  k >= 10 excluded by the order bound")


if __name__ == "__main__":
    main()
