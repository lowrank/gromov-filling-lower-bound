"""Check the certificate and integrate the corrected action directly.

Use Python 3.10+ with its standard library. The sibling profile_fourier
directory in the archive contains the original reference verifier and input.
"""
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

supplement = Path(__file__).resolve().parent.parent / "profile_fourier" / "supplement"
sys.path.insert(0, str(supplement))
from check_profile import verify, atan_bounds


def require(condition, message):
    if not condition:
        raise ValueError(message)


def coefficients(entry, denominator, length):
    """Return the polynomial cap U, integral c_b and first coefficient b_1."""
    if not entry:
        return (Q(0),) * 3
    cap, *row = entry
    a = [Q((length - i) * num, denominator * length)
         for i, num in enumerate(row)] + [Q(0)]
    b = [x - y for x, y in zip(a, a[1:])]
    return Q(cap, denominator), sum(x / (2*i + 1) for i, x in enumerate(b)), b[0]


def integrate(data):
    B, L = data["B"], len(data["ts"])
    radii = [Q(x, B) for x in data["r"]]
    boundary = sum(Q(h, B*j) + Q(t, 2*B*j**3)
                   for j, h, t in zip(range(3, 2*L+1, 2),
                                      data["h"][-1], data["ts"][1:]))
    original = corrected = boundary
    for k, (a, b) in enumerate(zip(radii, radii[1:])):
        left, right = [coefficients(e, B, L) for e in data["profile"][2*k:2*k+2]]
        # Both r*f and r*f_rad are quadratic on the interval.
        # Simpson's formula integrates their one-sided extensions exactly.
        for s, weight in [(0, 1), (Q(1, 2), 4), (1, 1)]:
            x = a + (b-a)*s
            lo = (1-s)*Q(data["f"][2*k], B) + s*Q(data["f"][2*k+1], B)
            U, c, b1 = [(1-s)*v + s*w for v, w in zip(left, right)]
            factor = (b-a)*Q(weight, 6)
            if k == 0:
                original += factor*x*lo
                corrected += factor*x*lo
            else:
                original += factor*x*(lo-b1+c/a)
                corrected += factor*(x*(lo-b1+U/a)+c-U)
    return original, corrected


def main():
    raw = gzip.decompress((supplement / "profile72.json.gz").read_bytes())
    digest = ("ecd0e6dd1c44c87de3913798cef0f096"
              "da113a396b6b74cde363511f833f644f")
    require(sha256(raw).hexdigest() == digest, "unexpected certificate")
    # The reference checker consumes its own copy of the integer rows.
    q, angular, profiles = verify(json.loads(raw))
    require((angular, profiles) == (286, 284), "incorrect matrix count")
    print("Angular matrices", angular, "profile matrices", profiles)
    original, corrected = integrate(json.loads(raw))
    require(original == q and corrected > q > 0, "action mismatch")
    upper = 16*atan_bounds(5)[1] - 4*atan_bounds(239)[0]
    target = 6194335172737
    require(32*10**12*corrected > target*upper, "strict bound failed")
    print("Floor of 10^18 times the original action", int(10**18 * q))
    print("Floor of 10^18 times the gain", int(10**18 * (corrected-q)))
    print("Floor of 10^18 times the corrected action", int(10**18 * corrected))
    print("Strict area bound in units of 10^-12", target)
    print("verified")


if __name__ == "__main__":
    main()
