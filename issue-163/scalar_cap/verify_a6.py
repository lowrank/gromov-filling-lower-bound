"""Standalone A6 replay from the A4 integer data. Python 3.10+ standard library."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

from scalar import A4, B, CELLS, DIGEST, L, load_candidate, require
from verify_caps import verify_caps

# Use the A4 job layout, original integer profile verifier, radial integral and
# original mixture cells. No output number from an earlier replay is an input.
sys.path.insert(0, str(A4))
import verify_candidate as a4  # noqa: E402


def check_programs():
    pins = (
        (a4, "860fe9f4da6208c373454a025085ee4aec4831271a890535161b8a16c83396c9"),
        (a4.mix, "c040104d7e0c1ced2bdb7f60d6e781fd2378b843e6420a373179032a0d9cc2b8"),
        (
            a4.profile,
            "5cc5fb7a95e3b3d8094e72aa0f7e337fcf92ad1ab3e6e5432b435f789f54be5a",
        ),
        (a4.radial, "e22086c46a0ee1104cf874ac9e94aa0f84927e66f6de624458f4fe26aae99484"),
    )
    for module, digest in pins:
        source = Path(module.__file__)
        require(
            sha256(source.read_bytes()).hexdigest() == digest,
            f"source mismatch: {source.name}",
        )


def interval(item):
    index, job = item
    pair = a4.mix.interval(job)
    if (index + 1) % 24 == 0 or index + 1 == CELLS:
        print("Checked mixture cell", index + 1, "of", CELLS, flush=True)
    return pair


def baseline(data):
    """Replay A4, including both PSD tests for each nonempty profile row."""
    work = a4.jobs(data)
    require(len(work) == CELLS, "unexpected A4 jobs")
    print("Starting A4 angular, profile, radial and mixture tests", flush=True)
    with ProcessPoolExecutor(max_workers=5) as pool:
        increments = pool.map(interval, enumerate(work))
        action, angular, profiles = a4.profile.verify(data)
        nonempty = sum(map(bool, data["profile"]))
        require(
            angular == 2 * CELLS + nonempty and profiles == 2 * nonempty,
            "A4 matrix counts",
        )
        print("Angular matrices", angular, "profile matrices", profiles, flush=True)
        original, radial = a4.radial.integrate(data)
        require(original == action and radial >= original > 0, "A4 radial action")
        pairs = list(increments)
    require(
        len(pairs) == CELLS and all(len(pair) == 2 for pair in pairs), "mixture rows"
    )
    g, old = (sum(column, Q(0)) for column in zip(*pairs, strict=True))
    require(g >= 0 and old >= 0, "A4 increments")
    tests = CELLS * (len(a4.mix.KNOTS) - 2)
    require(tests == 3420, "mixture test count")
    print("Interior mixture tests", tests, flush=True)
    return original, radial, g, old


def strict_units(total, pi_upper):
    require(total > 0 and pi_upper > 0, "area inputs")
    return 32 * total * 10**12 // pi_upper


def report(original, radial, g, old, new):
    before = radial + g + old
    after = radial + g + new
    require(after == before - old + new and new > old, "cap replacement")
    upper = 16 * a4.profile.atan_bounds(5)[1] - 4 * a4.profile.atan_bounds(239)[0]
    old_units = strict_units(before, upper)
    new_units = strict_units(after, upper)
    require(old_units == 6196401895196, "A4 regression threshold")
    require(new_units > old_units, "no strict threshold improvement")
    print("Action rows below are floored in units of 10^-18 after exact integration")
    for label, value in (
        ("Original profile action", original),
        ("Radial action", radial),
        ("Angular increment", g),
        ("Profile increment (A4, removed)", old),
        ("Profile increment (A6, replacement)", new),
        ("Replacement minus removed", new - old),
        ("Combined A4", before),
        ("Combined A6 = radial + angular + replacement", after),
    ):
        print(label, value * 10**18 // 1)
    print(
        f"Replayed A4 strict area bound {old_units // 10**12}.{old_units % 10**12:012d}"
    )
    print(
        f"Verified A6 strict area bound {new_units // 10**12}.{new_units % 10**12:012d}"
    )


def main():
    check_programs()
    data = load_candidate()
    print("A4 decompressed SHA256", DIGEST, flush=True)
    print("Cells", CELLS, "L", L, "B", B, flush=True)
    new = verify_caps(data)
    report(*baseline(data), new)


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -B verify_a6.py")
    main()
