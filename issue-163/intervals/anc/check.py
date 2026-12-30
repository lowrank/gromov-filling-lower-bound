"""Rational checks for Proposition 20.1 and Theorem 28.1.

Only the Python standard library is required.  All decisions use exact
fractions.  This script checks scalar arithmetic, not the geometric proofs.
"""
from fractions import Fraction as F


def radial_endpoint(p):
    """Enclose U_p(4) using 35 terms and the geometric tail."""
    term = 4 / (3 * p)
    partial = F(0)
    for k in range(35):
        partial += term
        term *= 2 * (k + 1 - 1 / p) / (3 * (k + F(3, 2)))
    return partial, partial + 3 * term


def arctangent_bounds(n):
    """Alternating bounds through degrees 15 and 17 at 1/n."""
    terms = [F((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(9)]
    return sum(terms[:-1]), sum(terms)


def check_growth():
    left = radial_endpoint(F(1799945, 10**6))[0]
    right = radial_endpoint(F(1799946, 10**6))[1]
    assert 10**7 * (left - 1) > 1
    assert 10**7 * (right - 1) < -1
    print("Prop. 20.1   1.799945 < p_0 < 1.799946")


def check_area():
    a, b = arctangent_bounds(5)
    c, d = arctangent_bounds(239)
    lo, hi = F("3.1415926535"), F("3.1415926536")
    assert lo < 16*a - 4*d < 16*b - 4*c < hi
    assert 8*hi**3 + 4*hi**2/3 < 32*lo**2
    # Independently evaluate the sum of the three moments and the
    # compressed expression for I.  The negative terms use upper bounds.
    moment_lo = 4*(4*lo**2*(lo/16) - 4*hi**3/12
                   + lo**4*(7*lo/16 - F(4,3)))
    simple_lo = lo**4*(7*lo/4 - F(16,3)) - hi**3/3
    lower = min(moment_lo, simple_lo)
    target = F("6.31897")
    assert target > 2*hi
    assert target*(target-2*lo) < lower/(8*hi)
    assert (target-2*hi)/12 > F("0.00298")
    print("Thm. 28.1    A + 12 T > 6.31897")
    print("             A <= 2 pi implies T > 0.00298")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization so assertions run.")
    check_growth()
    check_area()
