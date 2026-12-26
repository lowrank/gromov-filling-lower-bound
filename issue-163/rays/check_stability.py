"""Scalar estimates for the rotational comparison, using only rational numbers.

The analytic identities for geodesics, the Abel inversion, and the two
families proving sharpness are proved in stability.tex.
"""
from fractions import Fraction as Q


def check(condition):
    if not condition:
        raise ValueError("failed stability comparison")


def arc(q, n):
    return sum(Q((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(n))


def constants():
    pi_plus = 16*arc(5, 15) - 4*arc(239, 12)
    pi_minus = 16*arc(5, 14) - 4*arc(239, 13)
    check(3 < pi_minus < pi_plus < Q(22, 7))
    check(2*pi_minus*(2*pi_minus - Q(622441, 10**5)) > Q(36929, 10**5))
    # Bound sqrt(2) and B^(2/3)*(3/8)^(1/3), with B <= 7/6.
    root2, B, root3 = Q(99, 70), Q(7, 6), Q(4, 5)
    check(1 + Q(1, 2)/pi_minus < B)
    check(root2**2 > 2 and root3**3 > B**2*Q(3, 8))
    plus = Q(3, 2) + Q(2, 3)*root2*B
    minus = plus + pi_plus/8 + 2*root3
    check(plus < 3 and minus < 5 and pi_plus*root3 < 3)
    # Uniform positivity of the explicit Abel inverse at n >= 4.
    check(pi_plus < Q(9, 5)**2)
    check((4*Q(9, 5) + Q(1, 2))/16 < Q(1, 2))
    print("Return estimates, trapped volume and Abel positivity verified")


def half_periods(n):
    # Units are 1/(16 n^(3/2)). This recomputes both half-period sums
    # and checks the conversion to powers of S and to the excess ratio.
    check(n >= 4)
    upper = sum(Q(4*m + 1, 4*n) for m in range(n))
    lower = upper - Q(1, 4)
    check(lower == Q(n-1, 2) and upper == Q(2*n-1, 4))
    # S=1/(8 n^(3/2)), so S^(1/3)=1/(2 sqrt(n)).
    check(lower/(8*n) == (1-Q(1, n))/16)
    check(upper/(8*n) == (1-Q(1, 2*n))/16)
    check(lower/2 == Q(n-1, 4))
    print("n", n, "R_minus / S^(1/3) between", lower/(8*n), "and", upper/(8*n))


if __name__ == "__main__":
    constants()
    for idx in (4, 6, 17, 128, 1024, 4096):
        half_periods(idx)
