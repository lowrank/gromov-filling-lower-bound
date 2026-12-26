"""Verify the radial inequalities with the pole term and the strict area bound.

Python 3.10+, integers and rationals only.  Input: JSON (gzip) with
  B      scale (all reals below are integers divided by B)
  r      knots 0 = r_0 < ... < r_n = B
  h      knot values of h_j, j = 3, 5, ..., 2L-1
  c      knot values of the pole coefficient, zero at the first two knots
  ts     diagonal coefficients t_j (ts[0] = 0)
  f      the two one-sided values of the first entry on each interval
  poly   for each endpoint test four coefficient lists [va, ve, pa, pe]
  pole   for each endpoint test the point mass at the pole, times B

A list x stands for the even cosine polynomial (x_0 + 2 sum_{k>0} x_k cos 2ku)/B.
The weight of a test is V/(1-P/B) with V = va + |sin u| ve, and pa + |sin u| pe
is an approximate inverse of V used to bound the mean of 1/V.

Usage: check_pole.py certificate.json.gz [processes]
"""
import gzip
import json
import sys
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ValueError("invalid certificate")


def row(a, n):
    check(len(a) == n and all(type(x) is int for x in a))


def positive(A):
    n = len(A)
    for k in range(n):
        d = A[k][k]
        check(d > 0)
        for i in range(k + 1, n):
            y = A[i]
            x = y[k]
            for j in range(k + 1, i + 1):
                y[j] -= x * A[j][k] // d
            y[i] -= n


def convolution(a, b):
    # Each signed coefficient has absolute value at most M. Add M to
    # every product digit before extracting it in base 256**size.
    M = len(a) * max(1, max(map(abs, a))) * max(1, max(map(abs, b)))
    size = 1 + (2*M).bit_length() // 8

    def encode(x):
        return x.to_bytes(size, "little")

    def pack(x):
        def part(sign):
            digits = b"".join(encode(max(0, sign*t)) for t in x)
            return int.from_bytes(digits, "little")
        return part(1) - part(-1)

    n = len(a) + len(b) - 1
    bias = int.from_bytes(encode(M)*n, "little")
    digits = (pack(a)*pack(b) + bias).to_bytes(size*n, "little")
    return [int.from_bytes(digits[i:i+size], "little") - M
            for i in range(0, n*size, size)]


def atan_bounds(d):
    x = sum(Q((-1)**m, (2*m+1)*d**(2*m+1)) for m in range(18))
    return x, x + Q(1, 37*d**37)


PI_LOWER = 16*atan_bounds(5)[0] - 4*atan_bounds(239)[1]
PI_UPPER = 16*atan_bounds(5)[1] - 4*atan_bounds(239)[0]
PI_MID = (PI_LOWER + PI_UPPER)/2
SHIFT = 64
WIDE = 160

# Even cosine polynomials are kept as their one-sided coefficient lists.


def mul(a, b):
    """Coefficients of the product."""
    if not any(a) or not any(b):
        return [0]
    w = convolution(a[:0:-1] + a, b[:0:-1] + b)
    return w[len(a) + len(b) - 2:]


def add(a, b):
    n = max(len(a), len(b))
    a = a + [0]*(n - len(a))
    b = b + [0]*(n - len(b))
    return [x + y for x, y in zip(a, b)]


def sin2(a):
    """Coefficients of 4 sin(u)^2 times the polynomial: 4 sin^2 u = 2 - 2 cos 2u."""
    a = a + [0, 0]
    return [2*a[0] - 2*a[1]] + [2*a[k] - a[k-1] - a[k+1] for k in range(1, len(a) - 1)]


def tau_upper(a):
    """Upper bound, times 2**SHIFT, of the sum over all integers k of a_|k| tau(k), where
    (2/pi) tau(k) is the mean of |sin u| cos 2ku, tau(k) = -1/(4k^2-1)."""
    return (a[0] << SHIFT) - sum((2*a[k] << SHIFT) // (4*k*k - 1) for k in range(1, len(a)))


def tau_lower(a):
    return (a[0] << SHIFT) + sum((-2*a[k] << SHIFT) // (4*k*k - 1) for k in range(1, len(a)))


def over_pi_upper(x):
    """Upper bound of x/pi for a rational x."""
    return x/PI_LOWER if x >= 0 else x/PI_UPPER


def times_pi_upper(x):
    return x*PI_UPPER if x >= 0 else x*PI_LOWER


def weight(va, ve, pa, pe, B):
    """V = va + |sin| ve is positive and the mean of 1/V is at most one.

    Put g = V p with p = pa + |sin| pe.  If |g - 1| <= e < 1, then 1/V = p (2 - g) + (g-1)^2/V,
    hence mean(1/V) (1 - e^2) <= mean(p (2 - g))."""
    for x in (va, ve, pa, pe):
        check(len(x) > 0)
        row(x, len(x))
    X = add([4*t for t in mul(va, pa)], sin2(mul(ve, pe)))      # 4 B^2 g = X + |sin| Y
    Y = [4*t for t in add(mul(va, pe), mul(ve, pa))]
    e = abs(4*B*B - X[0]) + 2*sum(map(abs, X[1:])) + abs(Y[0]) + 2*sum(map(abs, Y[1:]))
    check(e < 4*B*B)
    # 16 B^3 mean(p (2 - g)) = R1 + (2/pi) R2
    R1 = 32*B*B*pa[0] - 4*mul(pa, X)[0] - sin2(mul(pe, Y))[0]
    H = add(mul(pa, Y), mul(pe, X))
    R2 = Q(32*B*B*tau_upper(pe) - 4*tau_lower(H), 1 << SHIFT)
    check(R1 + 2*over_pi_upper(R2) <= 16*B**3 - Q(e*e, B))
    # V has no zero because g > 0; its value at pi/2 is positive.
    check(sum((-1)**k * (2 if k else 1) * t for k, t in enumerate(add(va, ve))) > 0)


def moments(va, ve, n):
    """Integers within 1 of B times the mean of V cos 2ku, k < n.

    The mean of |sin u| cos 2qu is (2/pi) tau(q); the sums of ve_|i| tau(k-i) are read off
    one product with the table of floors of 2**WIDE tau(q)."""
    m = len(ve) - 1
    check(len(ve) < 2**20 and sum(map(abs, ve)) < 2**70)
    kern = [(-1 << WIDE) // (4*q*q - 1) for q in range(-m, n + m)]
    w = convolution(ve[:0:-1] + ve, kern)
    out = []
    for k in range(n):
        y = Q(2*w[k + 2*m], 1 << WIDE)/PI_MID
        out.append((va[k] if k < len(va) else 0) + round(y))
    return out


def gram(va, ve, pa, pe, B, P, t, d, top, left):
    """Positivity of the test matrix for the weight V/(1-P/B) and the pole mass P/B."""
    weight(va, ve, pa, pe, B)
    L = len(t)
    J = range(L)
    check(type(P) is int and 0 <= P < B)
    check(P > 0 or left[L] == 0)
    K = len(va)
    check(K < 2**20)
    v = moments(va, ve, 2*L)
    C = [[v[abs(i-j)] + v[i+j+1] for j in J] for i in J]
    S = [[v[abs(i-j)] - v[i+j+1] for j in J] for i in J]
    # Gram entries of the sines with (pi/4) sgn(sin u):
    #   va_0/j + 2 j sum_k va_k/(j^2-4k^2) + (pi/4)(ve_a - ve_{a+1}),  j = 2a+1.
    # Each of the two parts is within 1 of its rounded value.
    e = ve + [0]*(L + 1)
    cross = []
    for i in J:
        j = 2*i + 1
        x = (va[0] << SHIFT) // j
        x += sum((2*j*va[k] << SHIFT) // (j*j - 4*k*k) for k in range(1, K))
        cross.append(((x + (1 << (SHIFT-1))) >> SHIFT) + round(Q(e[i] - e[i+1], 4)*PI_MID))
    # Upper bounds in the Loewner order: Gershgorin for the rounding, pi from the right side.
    for i in J:
        C[i][i] += 2*L
        S[i][i] += 2*L + 2
        S[i].append(cross[i])
    mean = Q(tau_upper(ve), 1 << SHIFT)                      # (2/pi) mean is the |sin| part of <V>
    sq = times_pi_upper(times_pi_upper(Q(va[0], 8))) + times_pi_upper(mean/4)
    S.append(cross + [int(sq) + 1 + 2*L])
    G = B*(B-P)//(2*P) + 1 if P else 1
    for z in C:
        z.append(0)
    C.append([0]*L + [G])
    diag = [0] + [t[j]*L*d for j in range(1, L)] + [0]
    return C, S, top, left, diag, d


def integer_matrix(data, i, parts):
    C, S, top, left, diag, d = parts
    B, P, L = data["B"], data["pole"][i], len(C)-1
    scale = L*d*B*(B-P)
    A = [[x*scale for x in z] for z in C]
    for z in S:
        tmp = [sum(x*y for x, y in zip(z, top))]
        tmp += [z[0]*left[j] + z[j]*diag[j] for j in range(1, L+1)]
        A.append([sum(x*y for x, y in zip(tmp, c)) for c in C]
                 + [x*scale for x in z])
    return A


def blocks(data, i):
    B, r, h, c, t, f = (data[k] for k in ("B", "r", "h", "c", "ts", "f"))
    L = len(t)
    k, side = divmod(i, 2)
    z = k+side
    d = r[k+1]-r[k]
    check(d > 0)
    top = [L*d*f[i]]
    left = [0]
    for j in range(1, L):
        y = h[z][j-1]
        top.append(L*(d*y+r[z]*(h[k+1][j-1]-h[k][j-1])))
        left.append(L*d*(2*j+1)*y)
    top.append(L*(d*c[z]+r[z]*(c[k+1]-c[k])))
    left.append(L*d*c[z])
    check(len(data["poly"][i]) == 4)
    return gram(*data["poly"][i], B, data["pole"][i], t, d, top, left)


def test(data, i):
    positive(integer_matrix(data, i, blocks(data, i)))
    return True


def _init(path):
    global DATA
    with gzip.open(path, "rt") as src:
        DATA = json.load(src)


def _test(i):
    return test(DATA, i)


def radial_data(data):
    B, r, h, c, t, f, polys, pole = (data[k] for k in
                                     ("B", "r", "h", "c", "ts", "f", "poly", "pole"))
    n, L = len(r)-1, len(t)
    check(type(B) is int and B > 0 and n > 1 and L > 1)
    row(r, n+1)
    row(c, n+1)
    row(t, L)
    row(f, 2*n)
    row(pole, 2*n)
    check(len(h) == n+1 and len(polys) == 2*n)
    check(r[0] == t[0] == 0 and r[-1] == B)
    check(c[0] == c[1] == 0 and c[n] >= 0)
    for x in h:
        row(x, L-1)
    q = sum(Q(h[n][j-1], B*(2*j+1)) + Q(t[j], 2*B*(2*j+1)**3)
            for j in range(1, L))
    for i in range(2*n):
        k, side = divmod(i, 2)
        d = r[k+1]-r[k]
        check(d > 0)
        q += Q(f[i], B)*Q(d*(r[k]+r[k+1]+r[k+side]), 6*B**2)
    return q, Q(c[n], B), 2*n


def verify(data, path=None, jobs=1):
    # With jobs > 1 the workers read the certificate again from path, which must be the file of data.
    q, c1, count = radial_data(data)
    n = count//2
    if jobs > 1:
        from multiprocessing import Pool
        with Pool(jobs, _init, (path,)) as pool:
            check(all(pool.imap_unordered(_test, range(2*n), chunksize=1)))
    else:
        for i in range(2*n):
            test(data, i)
    return q, c1, count


def area_floor(q, c1):
    """Largest m for which the rational bounds for pi prove (32/pi) q + 4 pi c1 > m 10^-12."""
    lower = 32*q/(PI_UPPER if q >= 0 else PI_LOWER) + 4*PI_LOWER*c1
    m = int(lower*10**12)
    if m == lower*10**12:
        m -= 1
    check(m > 0)
    return m


if __name__ == "__main__":
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with gzip.open(sys.argv[1], "rt") as src:
        q, c1, count = verify(json.load(src), sys.argv[1], jobs)
    print("Angular matrices", count)
    print("Floor of 10^18 times the radial action", (10**18*q.numerator)//q.denominator)
    print("Floor of 10^18 times the pole coefficient at the boundary", (10**18*c1.numerator)//c1.denominator)
    print("Strict area bound in units of 10^-12", area_floor(q, c1))
    print("verified")
