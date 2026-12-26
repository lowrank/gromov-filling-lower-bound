"""Bounds for latitude losses, pointwise retesting and the scalar coefficient."""

import gzip
import json
import struct
from fractions import Fraction as Q
import check_ceiling as iv
from check_ceiling import I, rat, check, load_data
from check_pole import PI_UPPER
from check_wide import S

SCALE = 3 * S

iv.D = D = 1 << 1024
iv.PI = PI = 16 * iv.atan(5) - 4 * iv.atan(239)


def arc(z):
    v = z / (1 + (1 - z * z).sqrt())
    check(v.b * 2 <= D)
    x, s = v, rat(0)
    for n in range(64):
        s += x / (2 * n + 1)
        x = -x * v * v
    return PI / 2 - 2 * (s + I(0, x.b) / 129)


def coeff(znum, m, unit=100):
    z = rat(znum, unit)
    w = rat(unit - znum, unit + znum)
    t, a, b = rat(1), rat(0), rat(0)
    for i in range(25000):
        a += t
        v = (w * (2 * i + 1)) / (2 * i + 2)
        b += t * v
        t = t * v * v
        if t.b < (1024 if m > 2 else D >> 100):
            break
    tail = I(0, t.b) / (1 - w * w)
    a += tail
    b += tail
    rho = (1 - z * z).sqrt()
    out = []
    for i in range(1, m + 1):
        out.append(PI * rho * (a - b) / ((1 + z) * (4 * i - 2)))
        a, b = b, (4 * i * (1 + z * z) * b / (1 - z * z) - (2 * i - 1) * a) / (2 * i + 1)
    return out


def ball(q):
    return rat(q.numerator, q.denominator)


def radial(d, control):
    B = d["B"]
    accum = Q(0)
    pieces = []
    for i, (x, y) in enumerate(zip(d["r"], d["r"][1:])):
        delta = Q(y - x, 2 * B)
        for l in (0, 1):
            X = Q(x, B) + l * delta
            a, b, c, e = [Q(u, 8 * SCALE) for u in control[i][l]]
            v = [a, 3 * (b - a), 3 * (a - 2 * b + c), e - a + 3 * b - 3 * c]
            f = d["f"]
            slope = Q(f[2 * i + 1] - f[2 * i], 2 * B)
            v[0] += Q(f[2 * i], B) + l * slope
            v[1] += slope
            poly = [accum] + [Q(0)] * 5
            for m, value in enumerate(v):
                poly[m + 1] += X * delta * value / (m + 1)
                poly[m + 2] += delta * delta * value / (m + 2)
            pieces.append((i, X, delta, poly))
            accum = sum(poly)
    return pieces, accum


def cap(d, data, znum, pos):
    pieces, area = data
    if znum == 0:
        return area
    if znum == 100:
        return rat(0)
    B, r = d["B"], d["r"]
    g = coeff(znum, len(d["ts"]))
    R = g[0]
    i, X, h, poly = next(a for a in pieces if ball(a[1]).b < R.a and R.b < ball(a[1] + a[2]).a)
    s = (R - ball(X)) / ball(h)
    value = rat(0)
    for coeffi in reversed(poly):
        value = value * s + ball(coeffi)
    t = (B * R - r[i]) / (r[i + 1] - r[i])

    def mix(a, b):
        return (a + t * (b - a)) / B

    value += R * mix(d["c"][i], d["c"][i + 1]) * PI * arc(rat(znum, 100)) / 4
    for l in range(1, len(g)):
        y = mix(d["h"][i][l - 1], d["h"][i + 1][l - 1])
        value += (2 * l + 1) * g[l] * (R * y + g[l] * d["ts"][l] / (2 * B))
    # The b and diagonal terms are already incorporated in d.
    m = pos["m"]

    def gg(j):
        return mix(pos["knots"][i][m + j], pos["knots"][i + 1][m + j])

    value += (g[1] - R / 9) * (
        sum(gg(j) * (2 * j + 1) * g[j] for j in range(m)) + gg(m) * PI * arc(rat(znum, 100)) / 4
    )
    return 32 * value / PI


def read(path):
    with gzip.open(path + ".json.gz") as f:
        return json.load(f)


def load(which):
    d = load_data("pole160.json.gz")
    pos = read("tuned" if which else "position")
    ctrl = read(["old_controls", "controls", "flux_controls"][which])
    if which == 2:
        pos["flux"] = read("flux")
    m = pos["m"]
    check(m == 9 and len(ctrl) == 144 and len(pos["knots"]) == 145)
    for i, line in enumerate(pos["knots"]):
        for j in range(1, m):
            d["h"][i][j - 1] += line[j - 1]
        d["c"][i] += line[m - 1]
    for j, x in enumerate(pos.get("dt", [])):
        d["ts"][j + 1] += x
    pieces, q = radial(d, ctrl)
    B = d["B"]
    q += sum(
        Q(h, B * j) + Q(t, 2 * B * j**3)
        for j, h, t in zip(range(3, 2 * len(d["ts"]), 2), d["h"][-1], d["ts"][1:])
    )
    area = 32 * ball(q) / PI + 4 * PI * d["c"][-1] / B
    print("Action in 1e-12 units", area.a * 10**12 // D, area.b * 10**12 // D + 1, flush=True)
    return d, pos, ctrl, pieces, area


def bands(d, pos, ctrl, pieces, area):
    loss = 2 * PI - area
    a, prev = 0, area
    form2 = "flux" in pos
    losses = iter(
        [
            79251001,
            74145720,
            25440233,
            71575681,
            121077035,
            101794281,
            66921394,
            32363240,
            11114796,
            4088235,
        ]
    )
    shares = iter([134832, 126147, 43282, 121774, 205993, 173186, 113856, 55060, 18910, 6955])

    def in_bin(x, u, n):
        check(x.a * n > u * D and x.b * n < (u + 1) * D)

    for b in (1, 5, 10, 20, 30, 40, 50, 60, 70, 100):
        now = cap(d, (pieces, area), b, pos)
        y = 2 * PI * (b - a) / 100 + now - prev
        v = y / loss
        check(y.a > 0 and (y.b - y.a) * 10**12 < D)
        print(
            "band",
            a,
            b,
            "loss (1e-10)",
            y.a * 10**10 // D,
            y.b * 10**10 // D + 1,
            "share (ppm)",
            v.a * 10**6 // D,
            v.b * 10**6 // D + 1,
        )
        if form2:
            in_bin(y, next(losses), 10**10)
            in_bin(v, next(shares), 10**6)
        if b == 10:
            first = now
        if b == 50:
            mid = (2 * PI * 40 / 100 + now - first) / loss
            if form2:
                in_bin(mid, 614810, 10**6)
            print(
                "10 to 50 share (ppm)", mid.a * 10**6 // D, mid.b * 10**6 // D + 1, flush=True
            )
        a, prev = b, now


def lawlist():
    with gzip.open("directions.bin.gz") as f:
        raw = f.read()
    check(len(raw) == 2 * iv.M * iv.N)
    trig = iv.table()
    for x in struct.iter_unpack("<%dH" % iv.M, raw):
        P, Q, sig = iv.moments(x, trig)
        check(P[0].a > 0 and Q[0].a > 0)
        pp = [P[j] / (2 * j + 1) / P[0] for j in range(160)] + [PI / 4 / P[0]]
        qq = [Q[j] / (2 * j + 1) / Q[0] for j in range(160)] + [sig / Q[0]]
        yield pp, qq, 16 * P[0] * Q[0] / (PI * PI)


def line(d, pos, k, law):
    a, b, T = law
    B = d["B"]
    m = pos["m"]
    r = d["r"][k : k + 2]
    left, right = pos["knots"][k : k + 2]
    j = list(range(1, 320, 2)) + [1]
    out = []
    diag = sum(rat(t, B) * a[l] * b[l] for l, t in enumerate(d["ts"]))
    h = [[0] + d["h"][k + s] + [d["c"][k + s]] for s in (0, 1)]
    for s in (0, 1):
        row = (left, right)[s]

        def slope(x, y):
            return rat(r[s] * (y - x), B * (r[1] - r[0]))

        f = rat(1) / T - diag
        for l in range(1, 161):
            H = rat(h[s][l], B)
            f -= (H + slope(h[0][l], h[1][l])) * b[l] + j[l] * H * a[l]
        J = rat(0)
        for u, l in enumerate(list(range(m)) + [160]):
            g = rat(row[m + u], B)
            U = slope(left[m + u], right[m + u]) * b[l] + j[l] * g * a[l]
            f -= g * (a[1] - rat(1, 9)) * b[l] - U / 9
            J -= U
            if 0 < u < m:
                y = rat(row[2 * m + u], B)
                f += y * a[l] * b[1]
                J -= 3 * y * a[l]
        out.append((f, J))
    return out


def round_grid(n):
    u = [(rat(1), rat(1, 9))]
    for z in range(1, n):
        r, x = coeff(z, 2, n)
        u.append((r, x / r))
    u.append((rat(0), rat(0)))
    return u


def split(x):
    a, b, c, d = x
    v = (a + 3 * b + 3 * c + d) / 8
    return (a, (a + b) / 2, (a + 2 * b + c) / 4, v), (v, (b + 2 * c + d) / 4, (c + d) / 2, d)


def tested(items, laws, grid):
    d, pos, ctrl, _, area = items
    B = d["B"]
    n = len(grid) - 1
    err = [0] * n
    weighted = rat(0)
    for k in range(144):
        A, C = line(d, pos, k, laws[k])
        T = laws[k][2]
        x0, x1 = d["r"][k : k + 2]
        f0, f1 = d["f"][2 * k : 2 * k + 2]

        def value(y, z, s):
            return (y * (6 - s) + z * s) / 6

        for side in (0, 1):
            base = []
            slope = []
            for j in range(4):
                t = side * 3 + j
                base.append(
                    value(A[0], C[0], t)
                    - rat(f0 * (6 - t) + f1 * t, 6 * B)
                    - rat(ctrl[k][side][j], 24 * S)
                )
                slope.append(value(A[1], C[1], t))
                if "flux" in pos:
                    lam = rat(pos["flux"][k][t], 24 * S)
                    base[-1] += lam * laws[k][1][1]
                    slope[-1] -= 3 * lam
            tests = [(base, slope)]
            for _ in range(3):
                tests = [z for f, g in tests for z in zip(split(f), split(g))]
            for a, (f, g) in enumerate(tests):
                l = 8 * side + a
                u = rat(16 * x0 + l * (x1 - x0), 16 * B)
                v = rat(16 * x0 + (l + 1) * (x1 - x0), 16 * B)
                ix = [i for i in range(n) if grid[i][0].b >= u.a and grid[i + 1][0].a <= v.b]
                check(len(ix) > 0)
                X = I(grid[max(ix) + 1][1].a, grid[min(ix)][1].b)
                upper = [y + z * X for y, z in zip(f, g)]
                weighted += (
                    (v - u)
                    * sum(((4 - j) * u + (j + 1) * v) * e for j, e in enumerate(upper))
                    / 20
                )
                for i in ix:
                    xx = I(grid[i + 1][1].a, grid[i][1].b)
                    err[i] = max(err[i], max((T * (y + z * xx)).b for y, z in zip(f, g)))
    miss = 2 * PI * I(0, sum(err)) / n
    loss = 2 * PI - area
    scalar = 32 * weighted / PI

    def upper(title, x):
        print(title, "<", x.b * 10**10 // D + 1, flush=True)

    def lower(title, x):
        print(title, ">", (x.a * 10**10 - 1) // D, flush=True)

    print("Bounds in units of 1e-10")
    upper("integrated pointwise slack", miss)
    lower("gradient loss fraction", rat(1) - miss / loss)
    upper("scalar increment", scalar)
    upper("scalar action", area + scalar)
    lower("fraction ruled out for scalar changes", rat(1) - scalar / loss)
    return miss, loss, scalar


def log_lower(x):
    check(x > 1)
    w = (x - 1) / (x + 1)
    return 2 * sum(w ** (2 * i + 1) / (2 * i + 1) for i in range(24))


def obstruction(d, laws):
    a, b, c = Q(99, 100), Q(999993, 1000000), Q(295, 1000)
    B = d["B"]
    relevant = [
        k for k, (u, v) in enumerate(zip(d["r"], d["r"][1:])) if v > a * B and u < b * B
    ]
    upper = max(laws[k][1][1].b for k in relevant)
    print("Upper bound on trial b in units of 1e-9", upper * 10**9 // D + 1)
    check(upper * 10**9 < 294054788 * D and upper < D * c)
    R = (1 + b) * (1 - a) / ((1 - b) * (1 + a))
    log = 10 * log_lower(Q(2)) + log_lower(R / 2**10)
    value = (
        Q(1, 2) + (Q(1, 3) - c) * (log / 2 - (b - a)) - (b**3 - a**3) / 9 - (b * b - a * a) / 2
    )
    lower = 32 * value / PI_UPPER
    print("Conditional area lower bound in units of 1e-9", int(lower * 10**9), flush=True)
    check(lower > Q(6373399944, 10**9))


def jump_cost(data, laws):
    """Charge the jumps of the mean tangential ratio at prescribed radii."""
    d, pos, ctrl, pieces, area = data
    B = d["B"]

    def norm(v):
        return rat(sum(x * x for x in v), B * B).sqrt()

    def freq(v, start):
        return [(start + 2 * i) * x for i, x in enumerate(v)]

    t = max(abs(x) for x in d["ts"][1:])
    ratios = [x[1][1] for x in laws]
    total = rat(0)
    margin = D
    count = 0
    for k, U in enumerate(d["r"]):
        if 2 * U <= B or 5 * U >= 4 * B:
            continue
        count += 1
        w = 45 if 10 * U <= 7 * B else 35 if 4 * U <= 3 * B else 23
        # Bound the form with P1=0, adding either sign of w/100 [P3,Q1].
        r = rat(U, B)
        R = (1 - r * r) / (3 * r)
        h = freq(d["h"][k], 3)
        v = pos["knots"][k]
        g, gs, K = v[9:18], rat(abs(v[18]), B), v[19:27]
        pole = rat(142, 100)
        wave = rat(223, 100)
        err = (
            pole * rat(abs(d["c"][k]), B)
            + norm(g)
            + wave * gs
            + (R + (1 - r * r) / 9) * (norm(freq(g[1:], 3)) + pole * gs)
            + 3 * R * (norm(g[1:]) + wave * gs)
            + (1 + 3 * (R + r * r / 9)) * norm(K)
            + R * norm(freq(K, 3))
        )
        core = rat(t * t + sum(x * x for x in h[1:]), B * B) + (
            rat(abs(h[0]), B) + rat(w, 100)
        ) * (rat(abs(h[0]), B) + rat(w, 100))
        margin = min(margin, D - (core.sqrt() + err).b)
        jump = ratios[k] - ratios[k - 1]
        check(jump.a > 0)
        total += 32 * rat(w, 100) * r * r * jump / (3 * PI)
    print("Interior levels charged", count, "minimum margin in ppm", margin * 10**6 // D)
    check(margin > 0)
    print(
        "Interior jump cost and conditional area lower bounds in 1e-9 units",
        (total.a * 10**9 - 1) // D,
        ((area + total).a * 10**9 - 1) // D,
    )
    check(
        count == 34 and total.a * 10**9 > 77810920 * D and (area + total).a * 10**5 > 630221 * D
    )


def narrow_windows(data, laws):
    """A dual estimate for arbitrary BV means, including smoothed trial laws."""
    d, pos, ctrl, _, area = data
    B = d["B"]
    eps = Q(1, 100000)
    delta = ball(eps)
    weights = rat(0)
    gain = rat(0)
    count = 0

    def normsq(v):
        return sum(x * x for x in v)

    def norm(v):
        return normsq(v).sqrt()

    def freq(v):
        return [(3 + 2 * i) * x for i, x in enumerate(v)]

    t = rat(max(abs(x) for x in d["ts"]), B)
    check(t.b * 2 < D)
    check(max(abs(v) for line in ctrl for part in line for v in part) * 10 < 24 * S)
    pole, wave = rat(142, 100), rat(223, 100)
    margin = D
    for k, z in enumerate(d["r"]):
        if 2 * z <= B or 100 * z >= 79 * B:
            continue
        w = rat(44 if 10 * z <= 7 * B else 34 if 4 * z <= 3 * B else 21, 100)
        center = rat(z, B)
        count += 1
        check(Q(1, 2) + eps < Q(z, B) < Q(79, 100) - eps)
        check(min(laws[k][1][1].a, laws[k - 1][1][1].a) > 0)
        weights += center * delta
        gain += 32 * w * center * center * (laws[k][1][1] - laws[k - 1][1][1]) / (3 * PI)
        for a in (k - 1, k):
            u, v = d["r"][a : a + 2]
            check(max(abs(x) for x in d["f"][2 * a : 2 * a + 2]) * 10 < 14 * B)
            check(v - u > 2 * eps * B)
            r = center + I(-delta.b, delta.b)
            R = (1 - r * r) / (3 * r)
            C = R + (1 - r * r) / 9
            coord = (r * B - u) / (v - u)

            def pair(l, h):
                return (l + coord * (h - l)) / B, r * (h - l) / (v - u)

            f, df = zip(*(pair(l, h) for l, h in zip(pos["knots"][a], pos["knots"][a + 1])))
            h, dh = zip(*(pair(l, h) for l, h in zip(d["h"][a], d["h"][a + 1])))
            c, dc = pair(*d["c"][a : a + 2])
            g, gp, K = f[9:18], f[18], f[19:27]
            dg, dgp, dK = df[9:18], df[18], df[19:27]
            lam = rat(max(abs(x) for x in pos["flux"][a]), 24 * S)
            err = (
                pole * abs(c)
                + norm(g)
                + wave * abs(gp)
                + C * (norm(freq(g[1:])) + pole * abs(gp))
                + 3 * R * (norm(g[1:]) + wave * abs(gp))
                + (1 + 3 * (R + r * r / 9)) * norm(K)
                + R * norm(freq(K))
                + wave * abs(c + dc)
                + (norm(g) + wave * abs(gp)) / 9
                + C * (abs(g[0]) + norm(dg) + wave * abs(dgp))
                + R * norm(dK)
                + lam * (1 + 3 * (R + r * r / 9))
            )
            col = freq(h)
            col[0] += w
            row = [x + y for x, y in zip(h, dh)]
            alpha = (t * t + I(0, max(normsq(col).b, normsq(row).b))).sqrt()
            margin = min(margin, D - (alpha + err).b)
    # Triangle weight at each level. The f replacement costs less than two.
    penalty = 64 * weights / PI
    lower = area + gain - penalty
    print(
        "Windows",
        count,
        "margin ppm",
        margin * 10**6 // D,
        "gain (1e-9)",
        gain.a * 10**9 // D,
        "penalty upper",
        penalty.b * 10**9 // D + 1,
        "action lower",
        lower.a * 10**9 // D,
        flush=True,
    )
    check(count == 32 and margin > 0 and lower.a * 10**5 > 629160 * D)
    check(gain.a * 10**9 > 71478922 * D and penalty.b * 10**9 < 4286009 * D)
    r = rat(79, 100)
    check((32 * r * rat(44, 100) * (1 + r / delta) / (3 * PI)).b < 95000 * D)
    check((rat(629160, 10**5) - 95000 * rat(8, 10**8) - 2 * PI).a > 0)


if __name__ == "__main__":
    data = [load(i) for i in range(3)]
    for i, item in enumerate(data):
        print("Latitude bands of form", i, flush=True)
        bands(*item)
    print("Enclosing latitudes", flush=True)
    grid = round_grid(400)
    print("Enclosing trial moments", flush=True)
    laws = list(lawlist())
    obstruction(data[0][0], laws)
    jump_cost(data[2], laws)
    narrow_windows(data[2], laws)
    for i, item in enumerate(data):
        print("Testing form", i, flush=True)
        miss, loss, scalar = tested(item, laws, grid)
        Smax, Gmin, Imax, Amax, Lmin = [
            (15685653, 9733564019, 7436409, 62250568219, 9873685408),
            (14871143, 9747021524, 6774310, 62250785185, 9884759728),
            (14771657, 9748683736, 6732812, 62250814262, 9885451908),
        ][i]
        check(miss.b * 10**10 < Smax * D and (rat(1) - miss / loss).a * 10**10 > Gmin * D)
        check(scalar.b * 10**10 < Imax * D and (item[-1] + scalar).b * 10**10 < Amax * D)
        check((rat(1) - scalar / loss).a * 10**10 > Lmin * D)
    print("All bounds verified")
