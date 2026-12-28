"""Bound the inverse Gram matrices on retained coordinates and two shift columns.
All large matrices are rebuilt from the inputs in this directory.
"""

import json
from multiprocessing import Pool
from check_joint import upper_schur
from check_pole import check, blocks, row, integer_matrix, radial_data


def compress(data, i, Z, m):
    parts = blocks(data, i)
    C, S, _, _, _, step = parts
    B, P, L = data["B"], data["pole"][i], len(C) - 1
    n = 2 * (L + 1)
    check(len(Z) == n and 2 <= m <= L)
    for v in Z:
        row(v, 2)
    if P == 0:
        check(Z[L] == [0, 0])
    A = integer_matrix(data, i, parts)
    fac = L * step * (B - P)
    weight = fac * B * (B - P)
    # Border the matrix with columns obtained by applying the same
    # congruence to the retained coordinates and the two shifts.
    idx = list(range(m)) + [L]
    nb = 2 * len(idx) + 2
    for k in idx:
        A.append([fac * B * x for x in C[k]] + [0] * (L + 1 + nb))
    for k in idx:
        A.append([0] * (L + 1) + [-fac * B * x for x in S[k]] + [0] * nb)
    for b in range(2):
        a = [v[b] for v in Z[: L + 1]]
        bvec = [v[b] for v in Z[L + 1 :]]
        lhs = [fac * sum(x * y for x, y in zip(c, a)) for c in C]
        rhs = [-fac * sum(x * y for x, y in zip(s, bvec)) for s in S]
        A.append(lhs + rhs + [0] * nb)
    return weight, upper_schur(A, n)


def initialize(pole, shifts, m):
    global DATA, ZS, WIDTH
    WIDTH = m
    DATA, ZS = pole, shifts


def task(i):
    return compress(DATA, i, ZS[i // 2], WIDTH)


def run(data, shifts, m, jobs):
    base, c1, count = radial_data(data)
    check(len(shifts) * 2 == count and jobs > 0)
    if jobs == 1:
        initialize(data, shifts, m)
        result = list(map(task, range(count)))
    else:
        with Pool(jobs, initialize, (data, shifts, m)) as pool:
            result = []
            for i, x in enumerate(pool.imap(task, range(count))):
                if (i + 1) % 24 == 0:
                    print("Endpoint tests", i + 1, "of", count, flush=True)
                result.append(x)
    return base, c1, result


def load_base():
    with open("pole160.json") as f:
        data = json.load(f)
    # Rows in the original four-column table are indexed by endpoint.
    names = ["poly_A.json", "poly_E.json", "poly_U.json", "poly_G.json"]
    check(data["poly"] == names)
    columns = []
    for name in names:
        with open(name) as f:
            column = json.load(f)
        check(len(column) == 288)
        columns.append(column)
    data["poly"] = [list(row) for row in zip(*columns, strict=True)]
    with open("shifts.json") as f:
        shifts = json.load(f)
    return data, shifts
