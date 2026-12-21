#!/usr/bin/env python3
"""Exact scalar checks for the angular paper and the Fourier criterion.

No input files or third-party packages are needed. These calculations only
check the scalar inequalities specified below. They do not verify the
geometric arguments or calculate the neighborhood radius.
"""

from fractions import Fraction as F
from math import factorial


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def atan_bounds(x):
    """Alternating sums ending with a negative, then a positive term."""
    require(0 < x < 1, "arctangent argument")
    lower = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(8))
    return lower, lower + x**17 / 17


def trig_bounds(x, odd=False):
    """Alternating Taylor bounds for cosine, or for sine when odd."""
    require(0 < x <= F("1.16"), "Taylor argument")
    n = int(odd)
    lower = sum((-1)**j * x**(2*j+n) / factorial(2*j+n)
                for j in range(6))
    return lower, lower + x**(12+n) / factorial(12+n)


def check_angular():
    # Machin's identity gives pi = 16 atan(1/5) - 4 atan(1/239).
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    pi_lo, pi_hi = F("3.14159"), F("3.14160")
    require(pi_lo < 16*a - 4*d < 16*b - 4*c < pi_hi, "pi enclosure")
    r = F("2.32")
    slope = F(".73")
    require(trig_bounds(r/2, True)[1] < r*trig_bounds(r/2)[0],
            "tan(1.16) < 2.32")
    require(max(2*r/(1+r*r), 2/pi_lo) < slope, "slope estimate")
    # The common bound 2 sqrt(3) dominates cot(pi/8) + tan(pi/4).
    root3, root2 = F("1.7321"), F("1.4143")
    require(root3**2 > 3 and root2**2 > 2 and (2+root2)**2 < 12,
            "elementary radical comparisons")
    u = F(7, 10)
    require(16**2*u*(1-u)**3*(4*u-1)**4 > (5*slope+2*root3)**2,
            "m = 5 equal-gap competitor")
    b0, a0, q, h = F("3.9"), F(".94"), F(".72"), F("2.8")
    require(1-(b0/7)**2/6 >= a0, "sine lower bound")
    require(trig_bounds(b0-pi_lo)[0] > q, "cos(3.9) < -0.72")
    require(trig_bounds(pi_hi-h)[0] > a0, "cos(2.8) < -0.94")
    require(2-q*a0**2 > 0, "quadratic convexity")
    for x in (pi_lo, b0):
        require(2-q*((a0*x)**2-2)+2*x*(x-pi_lo) < 0,
                "quadratic endpoint bound")
    upper = slope + max(2*root3/7, 2/b0+(b0/49)/(1-(b0/7)**2/2))
    t = F(".64")
    require(F(2, 3)-F(2, 15)*F(".4")**2 >= t,
            "sin(2v)/(2v) <= 1 - 0.64 v^2")
    require((1+a0)*t > 1, "lower bound for the equal-gap quotient")
    require(upper < F("1.34") < (1+a0)**2/h, "m >= 7 separation")
    print("PASS  angular.pdf, Section 4: rational trigonometric bounds")


def check_integrals():
    # Unit-radius layer integrals in Theorem 8.1 and Corollary 9.2.
    def moment(j):
        return F(1, j+1)-F(2, j+2)+F(1, j+3)
    require(moment(0)/2 == F(1, 6), "mean profile coefficient")
    require(2*moment(4) == F(2, 105), "Fourier coefficient")
    require(F(4, 5)*F(1, 6*7) == 2*moment(4), "two layer integrals agree")
    print("PASS  hemisphere.pdf, Sections 8-9: layer integral constants")


if __name__ == "__main__":
    check_angular()
    check_integrals()
