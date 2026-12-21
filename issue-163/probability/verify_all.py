"""Replay all required certificates and check the final strict area bound."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import gzip
import json
import sys

import check_mixture as mix

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "degree_one"))
import verify as radial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def main(workers):
    path = BASE / "profile_fourier/supplement/profile72.json.gz"
    raw = gzip.decompress(path.read_bytes())
    require(sha256(raw).hexdigest() == mix.DATA, "unexpected input")
    data = json.loads(raw)
    # At zero width the original verifier uses only the first weight.
    # Check that the upper weight used here is literally the same.
    for profile, choices in zip(data["profile"], data["poly"]):
        if not profile:
            require(choices[0] == choices[-1], "zero-width endpoint")
    q, nmat, nprofile = radial.verify(data)
    require((nmat, nprofile) == (286, 284), "original matrix counts")
    original, corrected = radial.integrate(data)
    require(original == q, "original action")
    require(corrected >= Q(608127433516997210, 10**18), "radial input bound")
    require(16*radial.atan_bounds(5)[1]-4*radial.atan_bounds(239)[0]
            < Q(3141592653589793239, 10**18), "pi bound")
    print("Verified original angular, profile and radial inputs", flush=True)
    bound = mix.verify(path, workers)
    require(bound > Q(6195552004622, 10**12), "final bound")
    print("Verified strict bound 6.195552004622")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
