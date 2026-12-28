"""Exact finite checks of the endpoint geometry. Standard Python only."""
from itertools import combinations
from fractions import Fraction

def check_circle(n):
    # circumference 2*n, projective circumference n
    def distance(a, b):
        return min((a-b) % (2*n), (b-a) % (2*n))

    def arc(a, b):
        if (b-a) % (2*n) > n:
            a, b = b, a
        return {(a+i) % (2*n) for i in range(distance(a,b)+1)}

    def saturated(a, b):
        # Unit cells in the open missing interval, modulo n
        if (b-a) % (2*n) > n:
            a, b = b, a
        return {(b+i) % n for i in range(n-distance(a,b))}

    count, valid = 0, 0
    for b,c,d in combinations(range(1,2*n),3):
        count += 1
        total = distance(0,c)+distance(b,d)
        assert total >= max(distance(0,b)+distance(c,d),
                            distance(0,d)+distance(b,c))
        for a1,a2,b1,b2 in [(0,c,b,d),(b,d,0,c)]:
            p, q = distance(a1,a2),distance(b1,b2)
            if p==n or saturated(a1,a2) & saturated(b1,b2):
                continue
            valid += 1
            assert p+q >= n
            A = arc(a1,a2)
            B = {(x+n) % (2*n) for x in A}
            assert (b1 in A and b2 in B) or (b2 in A and b1 in B)
    return count,valid

a,b = map(sum,zip(*(check_circle(n) for n in range(2,27))))
print("Cyclic quadruples checked",a,"eligible ordered pairs",b)

# For a radial versus tangential model, test the squared speed inequality.
for i in range(-64,65):
    v=Fraction(i,64)
    assert 0 <= 1-v*v <= 2*(1-abs(v))
print("Longitude inequality passed")
