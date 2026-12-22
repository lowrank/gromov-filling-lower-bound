"""Produce scalar shifts and dyadic witnesses using integer branch and bound."""

from concurrent.futures import ProcessPoolExecutor
from heapq import heappop, heappush
import json
from pathlib import Path
import sys

from scalar import (
    B,
    DEGREE,
    DIGEST,
    L,
    MAX_DEPTH,
    bisect,
    initial,
    load_candidate,
    require,
)


def ceiling(num, den):
    return -(-num // den)


def solve(item):
    index, row = item
    if not row:
        return None, 0, 0
    den, nums = initial(row)
    end = int(nums[-1] > nums[0])
    best = ceiling(nums[-1] if end else nums[0], den)
    witness = (end, 0)
    heap = [(-ceiling(max(nums), den), 0, 0, nums)]
    splits = depth_seen = 0
    while heap:
        negative_upper, depth, offset, node = heappop(heap)
        if -negative_upper <= best:
            break
        require(depth < MAX_DEPTH, f"depth at endpoint {index}")
        children = bisect(node)
        splits += 1
        depth += 1
        depth_seen = max(depth_seen, depth)
        child_den = den << (DEGREE * depth)
        center = ceiling(children[0][-1], child_den)
        if center > best:
            best = center
            witness = (2 * offset + 1, depth)
        for side, child in enumerate(children):
            upper = ceiling(max(child), child_den)
            if upper > best:
                heappush(heap, (-upper, depth, 2 * offset + side, child))
    shift = row[0] - best
    require(0 <= shift <= row[0], f"shift range at endpoint {index}")
    return [shift, *witness], splits, depth_seen


def main(path):
    rows = load_candidate()["profile"]
    with ProcessPoolExecutor(max_workers=5) as pool:
        results = list(pool.map(solve, enumerate(rows)))
    records = [rec for rec, _, _ in results]
    certificate = dict(source_sha256=DIGEST, B=B, L=L, endpoints=records)
    # Refuse to overwrite an existing certificate.
    with path.open("x", encoding="utf-8") as out:
        json.dump(certificate, out, indent=1)
        out.write("\n")
    print("Rows", len(rows), "nonempty", sum(bool(row) for row in rows))
    print(
        "Splits",
        sum(res[1] for res in results),
        "max depth",
        max(res[2] for res in results),
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B make_caps.py NEW_FILE.json")
    main(Path(sys.argv[1]))
