#!/usr/bin/env python3
"""Exact finite tests for Angular refinements and the filling area of the circle.

The projection tests check every entry in the quadratic forms on data over
a fixed grid. The variance and three-point tests use rational directions
and scalar input. The tests do not check any continuous or geometric limit.
"""
from fractions import Fraction as F


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def twice_cos(k, n):
    """Coefficients of z^k+z^(-k) for z=exp(i*pi/n), reduced by z^n=-1."""
    out = [0]*n
    for exponent in (k, -k):
        q, r = divmod(exponent, n)
        out[r] += 1 if q % 2 == 0 else -1
    return tuple(out)


def test_grid(n):
    # A product e_a dot e_b is cos((a-b)*pi/n). Each matrix entry
    # has only one such factor plus a diagonal Kronecker delta.
    require(n >= 2 and n & (n-1) == 0, "grid size")
    for a in range(n):
        for b in range(n):
            # mean(z^2)-|2 mean(z e)|^2/2, coefficient of cos(a-b)
            left = F(1 if a == b else 0, n) - F(2, n*n)
            right = F(0)
            stride = 1
            while n//stride >= 4:
                size = n//stride
                if (a-b) % stride == 0:
                    sign = -1 if ((a-b)//stride) % 2 else 1
                    # One common node, weight size/(8n), coefficient
                    # 4/size times the alternating sign at both labels.
                    right += F(size, 8*n)*F(4, size)**2*sign
                stride *= 2
            require(all((left-right)*c == 0 for c in twice_cos(a-b, n)),
                    "tree quadratic form")
    # z^(j+s) + z^(j-s) = z^j (2 cos(s*pi/n)), which is the
    # reindexing used for midpoint errors, including the wrapped ends.
    stride = 1
    while n//stride >= 4:
        for j in range(n):
            for axis in (0, n//2):
                k = j-axis
                lhs = [x+y for x, y in zip(twice_cos(k+stride, n),
                                            twice_cos(k-stride, n))]
                rhs = [0]*n
                for power, coefficient in enumerate(twice_cos(k, n)):
                    for shift in (-stride, stride):
                        q, r = divmod(power+shift, n)
                        rhs[r] += coefficient if q % 2 == 0 else -coefficient
                require(lhs == rhs, "midpoint identity")
        stride *= 2
    print(f"PASS  N = {n:2}, all {n*n} entries and wrapped midpoint shifts")


def direction(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def sine(a, b):
    return a[0]*b[1]-a[1]*b[0]


def test_variance():
    # Half-angle parameters give rational unit directions. The graph
    # u(a) = sin(3a)/5 is an admissible example with a higher harmonic.
    labels = [direction(F(i, 17)) for i in range(18)]
    u = [(3*y-4*y**3)/5 for x, y in labels]
    weights = [1/(1-x*x) for x in u]
    for anchor, a in enumerate(labels):
        ids = [j for j in range(len(labels)) if j != anchor]
        slopes = {j: (u[j]-u[anchor]*dot(a, labels[j]))/sine(a, labels[j])
                  for j in ids}

        def combine(indices):
            if len(indices) == 1:
                i = indices[0]
                return weights[i], slopes[i], F(0)
            k = len(indices)//2
            p, l, e = combine(indices[:k])
            q, r, f = combine(indices[k:])
            return p+q, (p*l+q*r)/(p+q), e+f+p*q/(p+q)*(l-r)**2

        mass, mean, summed = combine(ids)
        direct = sum(weights[i]*(slopes[i]-mean)**2 for i in ids)
        triples = F(0)
        for i in ids:
            for j in ids:
                if i == j:
                    continue
                ab, ac = sine(a, labels[i]), sine(a, labels[j])
                bc = sine(labels[i], labels[j])
                det = u[anchor]*bc-u[i]*ac+u[j]*ab
                q = det**2/(4*abs(ab*bc*ac))
                triples += weights[i]*weights[j]*q*abs(bc/(ab*ac))
        require(direct == summed == 2*triples/mass, "variance decomposition")
    print("PASS  weighted split and triple identities at 18 anchors")


if __name__ == "__main__":
    for size in (2, 4, 8, 16, 32, 64):
        test_grid(size)
    test_variance()
