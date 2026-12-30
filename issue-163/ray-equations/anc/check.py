"""Check the arithmetic in Lemma 12.2 with Python 3.8 or later.

The paper converts monomials to Bernstein coefficients. Here we use
exact rational interpolation on a tensor grid. No dependencies are needed.
"""
from fractions import Fraction as Q
from math import comb


def polynomial(name, sign, y, x):
    """The first variable y is r for P_L and v for the other rows."""
    zeta = (Q(426, 1000) + Q(7, 5)*(x - Q(785, 1000))
            if sign == "+" else
            Q(152, 1000) - Q(7, 5)*(x - Q(786, 1000)))
    v = y*y if name == "P_L" else y
    linear = Q(3144, 1000) - Q(144, 1000)*v
    if name == "P_L":
        return (((4-v)*x)**2 - v*(3 - 3*v*x*x + (y*x)**3)**2
                - linear**2*zeta)
    q0 = 1 - Q(3, 2)*x*x*(1-v)
    k0 = (4-v-v*v*x*x)*q0 - 2*v*x*x*(4-2*v)
    if name == "K":
        return k0 - v*x**3*(3-v)
    a0 = 1-v*x*x
    p = (3-v)*((4-v)**2*x*x - v**4*x**6 - linear**2*zeta) + 6*v*a0*k0
    if name == "P_0":
        return p - 9*v*(3-v)*a0*a0
    if name == "P_1":
        return q0*p - Q(3, 4)*v**3*x**6*(3-v)**2
    raise ValueError(name)


def grid(d):
    # The final point checks consistency with the stated degree.
    return [Q(i, d+1) for i in range(d+2)]


def solve_columns(d, values):
    """Solve for Bernstein coefficients in each column by elimination."""
    rows = []
    for s, samples in zip(grid(d), values):
        basis = [comb(d, i)*s**i*(1-s)**(d-i) for i in range(d+1)]
        rows.append(basis + list(samples))
    for i in range(d+1):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [x-row[i]*p for x, p in zip(row, rows[i])]
    if any(rows[-1]):
        raise ArithmeticError("Extra interpolation point disagrees")
    return [row[d+1:] for row in rows[:-1]]


def minimum(name, sign, degrees, bounds):
    m, n = degrees
    a, b, c, d = bounds
    ys = [a+(b-a)*s for s in grid(m)]
    xs = [c+(d-c)*s for s in grid(n)]
    values = [[polynomial(name, sign, y, x) for x in xs] for y in ys]
    first = solve_columns(m, values)
    coeff = solve_columns(n, zip(*first))
    return min(min(row) for row in coeff)


def check():
    t = Q(5, 4)
    cosine_lower = 1-t**2/2+t**4/24-t**6/720
    sine_upper = t-t**3/6+t**5/120
    difference = t*cosine_lower-(1-3*t*t/8)*sine_upper
    if difference != Q(6125, 9437184):
        raise ArithmeticError("Taylor comparison failed")
    print("Taylor lower bound:", difference)
    rows = [
        ("K",   (3, 4), (".49", "1", "2/3", ".686"), (136, 136)),
        ("P_L", (8, 6), ("0", ".7", ".686", "1.1"), (21584, 17239)),
        ("P_L", (8, 6), ("0", "1", ".875", "1.1"), (3736, 475876)),
        ("P_0", (5, 6), (".49", "1", ".686", ".875"), (397, 1666)),
        ("P_1", (6, 8), (".49", "1", ".686", ".875"), (43672, 474884)),
    ]
    for name, degrees, rectangle, expected in rows:
        a, b, c, d = map(Q, rectangle)
        observed = []
        for sign in ("+", "-"):
            boxes = [(a, b, c, d)]
            if name == "P_0" and sign == "+":
                mid = (c+d)/2
                boxes = [(a, b, c, mid), (a, b, mid, d)]
            least = min(minimum(name, sign, degrees, box) for box in boxes)
            if least <= 0:
                raise ArithmeticError((name, sign, least))
            observed.append(100000*least.numerator//least.denominator)
        print(name, rectangle, *observed)
        if tuple(observed) != expected:
            raise ArithmeticError((observed, expected))
    if 2*Q(426, 1000)+Q(152, 1000) != Q(251, 250):
        raise ArithmeticError("Three-sheet sum failed")
    print("All Bernstein entries and the three-sheet sum verified.")


if __name__ == "__main__":
    check()
