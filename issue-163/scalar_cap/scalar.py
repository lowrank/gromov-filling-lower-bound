"""Exact A6 input and polynomial operations, in original A4 integer units."""

from functools import lru_cache
import gzip
from hashlib import sha256
import json
from math import comb, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
A4 = HERE.parent / "modes128"
CANDIDATE = A4 / "modes128.json.gz"
DIGEST = "b034a72dafd32f9dc1319e48801152c190485f23397fe5133a3bae0d360791ad"
L = 128
B = 1 << 50
CELLS = 228
DEGREE = L - 1
MAX_DEPTH = 96
CERTIFICATE = HERE / "caps.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def load_candidate():
    raw = gzip.decompress(CANDIDATE.read_bytes())
    require(sha256(raw).hexdigest() == DIGEST, "A4 candidate digest mismatch")
    data = json.loads(raw)
    require(data["B"] == B and len(data["ts"]) == L, "A4 dimensions")
    mesh = data["r"]
    require(len(mesh) == CELLS + 1 and mesh[0] == 0 and mesh[-1] == B, "mesh ends")
    require(all(type(x) is int for x in mesh), "mesh integer type")
    require(all(x < y for x, y in zip(mesh, mesh[1:])), "mesh order")
    rows = data["profile"]
    require(len(rows) == 2 * CELLS and rows[:2] == [[], []], "profile layout")
    for i, row in enumerate(rows[2:], 2):
        require(type(row) is list and len(row) == L + 1, f"profile length {i}")
        require(all(type(x) is int for x in row), f"profile integer type {i}")
        require(row[0] >= 0, f"negative cap {i}")
    return data


@lru_cache(maxsize=1)
def transform():
    """Bernstein coefficients of G(2t-1)/L, all with denominator den.

    T_k(2t-1) is the real part of (sqrt(t) + i sqrt(1-t))^(2k).
    Elevate each term to degree n with (t + (1-t))^(n-k).
    """
    n = DEGREE
    choose = [comb(n, j) for j in range(L)]
    scale = lcm(*choose)
    matrix = [[0] * L for _ in range(L)]
    for k in range(L):
        elev = [comb(n - k, j) for j in range(n - k + 1)]
        factor = L if k == 0 else 2 * (L - k)
        for i in range(k + 1):
            a = (-1) ** (k - i) * comb(2 * k, 2 * i)
            for q, b in enumerate(elev):
                matrix[i + q][k] += a * b
        for j in range(L):
            matrix[j][k] *= factor * (scale // choose[j])
    return L * scale, matrix


def initial(row):
    """Return denominator and integer Bernstein numerators of G/L."""
    den, transform_matrix = transform()
    w = row[1:]
    return den, [
        sum(a * b for a, b in zip(v, w, strict=True)) for v in transform_matrix
    ]


def bisect(nums):
    """Half-interval coefficients by exact de Casteljau. Denominator gains 2^n."""
    left, right = [], []
    for shift in range(DEGREE, -1, -1):
        left.append(nums[0] << shift)
        right.append(nums[-1] << shift)
        nums = [a + b for a, b in zip(nums, nums[1:])]
    return left, right[::-1]


def chebyshev_value(row, numerator, denominator):
    """Evaluate G(x) at x=numerator/denominator, returning exact numerator and scale."""
    # Integer recurrence for denominator^k T_k(x).
    previous, current = 1, numerator
    scale = denominator
    total = L * row[1] * denominator + 2 * (L - 1) * row[2] * numerator
    for k in range(2, L):
        previous, current = current, 2 * numerator * current - denominator**2 * previous
        scale *= denominator
        total = total * denominator + 2 * (L - k) * row[k + 1] * current
    return total, scale
