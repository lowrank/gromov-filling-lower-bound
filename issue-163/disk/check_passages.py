"""Check the passage counts and constants in Section 6. Standard library."""
from fractions import Fraction as F


def steps(r, p, cutoff):
    # Heights and cutoff in units of pi. Strict inequality at the top.
    if r <= cutoff:
        return 0
    return -((cutoff-r)//(2*p))


def check():
    count = 0
    for n in [3, 5, 7, 11]:
        for i in range(17):
            a = F(i,16)
            for j in range(1,25):
                p = F(j,25)
                height = (a-p)/n
                for cutoff in [F(1,50), F(1,128), (1-p)/n, F(1,23)]:
                    weight = steps(height,p,cutoff) - steps(height-2*p/n,p,cutoff)
                    number = a - n*cutoff
                    intervals = sum((2*n*k+1)*p < number <= (2*n*k+3)*p
                                    for k in range(1+int(1/(2*n*p))))
                    if weight != intervals or (cutoff == (1-p)/n and weight):
                        raise ArithmeticError((n,a,p,cutoff))
                    count += 1
    pi_lo, pi_hi = F(314,100), F(22,7)
    if not F(2,3)+pi_hi**2/108 < pi_lo/4:
        raise ArithmeticError("slow case")
    if not F(175,256) > pi_hi**2/16:
        raise ArithmeticError("fast case")
    if not F(3,2)*(F(1,2)) < pi_lo/4:
        raise ArithmeticError("joining cylinder")
    print(count, "passage counts and the three comparisons passed")


if __name__ == "__main__":
    check()
