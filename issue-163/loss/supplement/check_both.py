"""Verify all three actions from scratch, keeping the endpoint calculation common."""

import json
import gzip
import sys
from check_pole import area_floor, check
from compress import run, load_base
import check_wide
import old_controls


def read(name):
    with gzip.open(name + ".json.gz") as f:
        return json.load(f)


def main(jobs):
    data, shifts = load_base()
    verify(data, *run(data, shifts, 9, jobs))


def verify(data, base, c, records):
    original, current = read("position"), read("tuned")
    check(original["m"] == current["m"] == 9)
    check(original["N"] == current["N"] == 64)
    for package, params, target, name, extra in [
        (old_controls, original, 6224313181007, "old_controls", []),
        (check_wide, current, 6224401087471, "controls", []),
        (check_wide, current, 6224408145006, "flux_controls", [read("flux")]),
    ]:
        q, p, control = package.correction(data, records, params, *extra)
        check(c + p >= 0)
        value = area_floor(base + q, c + p)
        print("Strict area bound in units of 10^-12", value, flush=True)
        check(value == target)
        check(control == read(name))
        print("Rebuilt and matched", name, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
