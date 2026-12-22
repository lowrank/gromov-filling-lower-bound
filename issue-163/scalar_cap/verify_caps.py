"""Verify every A6 scalar inequality, both signs and integer optimality."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import comb

from scalar import (
    B,
    CELLS,
    CERTIFICATE,
    DEGREE,
    DIGEST,
    L,
    MAX_DEPTH,
    bisect,
    chebyshev_value,
    initial,
    load_candidate,
    require,
)


def unique_object(entries):
    result = {}
    for key, value in entries:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def records(raw):
    body = json.loads(raw, object_pairs_hook=unique_object)
    require(
        type(body) is dict and set(body) == {"source_sha256", "B", "L", "endpoints"},
        "certificate schema",
    )
    require(body["source_sha256"] == DIGEST, "certificate source")
    for name, expected in (("B", B), ("L", L)):
        require(type(body[name]) is int and body[name] == expected, f"bad {name}")
    values = body["endpoints"]
    require(type(values) is list and len(values) == 2 * CELLS, "endpoint count")
    return values


@lru_cache(maxsize=1)
def grid_basis():
    # These n+1 nodes check equality of the two degree-n polynomials.
    # They play no role in the sign proof on the continuous interval.
    n = DEGREE
    return [
        [comb(n, j) * h**j * (n - h) ** (n - j) for j in range(L)] for h in range(L)
    ]


def check_conversion(row, den, nums, index):
    n = DEGREE
    for h, basis in enumerate(grid_basis()):
        value, scale = chebyshev_value(row, 2 * h - n, n)
        require(scale == n**n, "recurrence scale")
        reconstructed = L * sum(a * b for a, b in zip(nums, basis, strict=True))
        require(reconstructed == den * value, f"basis conversion at {index}, node {h}")


def continuous_range(nums, top, index):
    """Prove 0 <= G/L <= N-m from exact integer Bernstein numerators."""
    stack = [(nums, top, 0)]
    splits = max_depth = 0
    while stack:
        coeffs, limit, depth = stack.pop()
        require(len(coeffs) == L and limit >= 0, "invalid node")
        max_depth = max(max_depth, depth)
        if min(coeffs) >= 0 and max(coeffs) <= limit:
            continue
        require(
            0 <= coeffs[0] <= limit and 0 <= coeffs[-1] <= limit,
            f"endpoint outside claimed range at {index}, depth {depth}",
        )
        require(depth < MAX_DEPTH, f"unresolved range at {index}")
        left, right = bisect(coeffs)
        require(
            left[0] == coeffs[0] << DEGREE
            and left[-1] == right[0]
            and right[-1] == coeffs[-1] << DEGREE,
            "subdivision endpoints",
        )
        stack.append((right, limit << DEGREE, depth + 1))
        stack.append((left, limit << DEGREE, depth + 1))
        splits += 1
    return splits, max_depth


def check_endpoint(job):
    index, row, record = job
    if index < 2:
        require(not row and record is None, "cell zero must have no shift")
        return 0, 0, 0
    require(
        type(record) is list
        and len(record) == 3
        and all(type(x) is int for x in record),
        f"invalid record at {index}",
    )
    shift, position, depth = record
    require(0 <= shift <= row[0], f"shift out of range at {index}")
    require(
        0 <= depth <= MAX_DEPTH and 0 <= position <= 1 << depth,
        f"witness outside [0,1] at {index}",
    )
    # Direct exact evaluation, independent of the coefficient conversion.
    bound = row[0] - shift
    num, scale = chebyshev_value(row, 2 * position - (1 << depth), 1 << depth)
    require(
        L * (bound - 1) * scale < num <= L * bound * scale,
        f"shift is false or not the largest integer at {index}",
    )
    den, nums = initial(row)
    check_conversion(row, den, nums, index)
    splits, deepest = continuous_range(nums, den * bound, index)
    return shift, splits, deepest


def integrate_shifts(mesh, shifts):
    require(len(mesh) == CELLS + 1 and len(shifts) == 2 * CELLS, "integral dimensions")
    require(shifts[:2] == [0, 0], "first cell")
    num = 0
    simpson = Q(0)
    for k, (x, y) in enumerate(zip(mesh, mesh[1:])):
        p, q = shifts[2 * k : 2 * k + 2]
        num += (y - x) * ((3 * B - 2 * x - y) * p + (3 * B - x - 2 * y) * q)
        dx = Q(y - x, B)
        for t, weight in ((0, 1), (Q(1, 2), 4), (1, 1)):
            r = Q(x, B) + t * dx
            tau = ((1 - t) * p + t * q) / Q(B)
            simpson += dx * weight * (1 - r) * tau / 6
    result = Q(num, 6 * B**3)
    require(result == simpson and result > 0, "independent integration")
    return result


def verify_caps(data):
    raw = CERTIFICATE.read_bytes()
    values = records(raw)
    work = [
        (i, row, rec)
        for i, (row, rec) in enumerate(zip(data["profile"], values, strict=True))
    ]
    with ProcessPoolExecutor(max_workers=5) as pool:
        rows = list(pool.map(check_endpoint, work, chunksize=3))
    shifts, splits, depths = zip(*rows, strict=True)
    print("A6 certificate SHA256", sha256(raw).hexdigest(), flush=True)
    print("Scalar ranges and integer witnesses", len(rows) - 2, "empty", 2, flush=True)
    print("Bernstein splits", sum(splits), "max depth", max(depths), flush=True)
    return integrate_shifts(data["r"], list(shifts))


if __name__ == "__main__":
    verify_caps(load_candidate())
    print("Scalar checks only. Run verify_a6.py for the complete replay.")
