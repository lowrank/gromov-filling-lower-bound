"""A4 exact certificate replay. Python 3.10+ standard library only."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

import check_mixture_L as mix

ISSUE = Path(__file__).resolve().parents[2] / "issue-163"
sys.path[:0] = [
    str(ISSUE / "degree_one"),
    str(ISSUE / "profile_fourier/supplement"),
]
import check_profile as profile  # noqa: E402
import verify as radial  # noqa: E402

PINNED = {"b034a72dafd32f9dc1319e48801152c190485f23397fe5133a3bae0d360791ad"}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def jobs(data):
    B, ts = data["B"], data["ts"]
    L = len(ts)
    require(type(B) is int and B > 0 and L > 76, "invalid scale or mode count")
    r, h = data["r"], data["h"]
    n = len(r) - 1
    require(
        n > 0 and len(h) == n + 1 and all(len(row) == L - 1 for row in h),
        "nodal dimensions",
    )
    require(
        len(data["f"]) == len(data["poly"]) == len(data["profile"]) == 2 * n,
        "endpoint dimensions",
    )
    positions = []
    for row, low, choices in zip(data["profile"], data["f"], data["poly"], strict=True):
        require(type(row) is list and len(row) in (0, L + 1), "profile row dimension")
        require(len(choices) in (1, 2), "weight count")
        require(row or choices[0] == choices[-1], "unchecked zero-width weight")
        positions.append((row, low, choices[-1][0]))
    return [
        (r[k], r[k + 1], h[k], h[k + 1], ts, positions[2 * k : 2 * k + 2], B, L)
        for k in range(n)
    ]


def verify_candidate(path):
    raw = gzip.decompress(path.read_bytes())
    digest = sha256(raw).hexdigest()
    require(digest in PINNED, "candidate digest mismatch")
    data = json.loads(raw)
    work = jobs(data)
    n = len(work)
    print("SHA256", digest, flush=True)
    print("Cells", n, "L", len(data["ts"]), "B", data["B"], flush=True)
    with ProcessPoolExecutor(max_workers=5) as pool:
        increments = pool.map(mix.interval, work)
        action, angular, profiles = profile.verify(data)
        positive = sum(map(bool, data["profile"]))
        require(
            angular == 2 * n + positive and profiles == 2 * positive, "matrix counts"
        )
        print("Angular matrices", angular, "profile matrices", profiles, flush=True)
        original, corrected = radial.integrate(data)
        require(
            original == action and corrected >= original > 0, "radial action mismatch"
        )
        g, tau = (sum(col, Q(0)) for col in zip(*increments))
    require(g >= 0 and tau >= 0, "negative increment")
    total = corrected + g + tau
    print("Interior mixture tests", n * (len(mix.KNOTS) - 2))
    for label, value in (
        ("Profile", original),
        ("Radial", corrected),
        ("Angular increment", g),
        ("Cap shift increment", tau),
        ("Combined", total),
    ):
        print(label, "floor in units of 10^-18", value * 10**18 // 1)
    pi_upper = 16 * profile.atan_bounds(5)[1] - 4 * profile.atan_bounds(239)[0]
    require(pi_upper > 0, "pi upper enclosure")
    units = 32 * total * 10**12 // pi_upper
    require(units > 6196337442801, "strict improvement failed")
    print(f"Verified strict area bound {units // 10**12}.{units % 10**12:012d}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B verify_candidate.py candidate.json.gz")
    verify_candidate(Path(sys.argv[1]))
