"""Check the last-interval comparison in Section 7."""
import gzip
import json
from fractions import Fraction as Q

from check_profile import check, profile

with gzip.open("profile72.json.gz", "rt") as src:
    data = json.load(src)
B = data["B"]
check(B == 2**50 and len(data["ts"]) == 76 and len(data["r"]) == 73)
for i, floor, base, span in (
    (142, 138149, 732205537145366, 31230617479165),
    (143, 131799, 765982242071115, 10953345746685),
):
    _, width, inc = profile(data["profile"][i], data["r"][71], 76, B)
    check(data["f"][i] == base and width == span)
    uncorrected = Q(base, B) + inc
    upper = Q(base + width, B)
    check(floor < 10**5 * uncorrected < floor + 1)
    check(uncorrected > Q(131, 100) and upper < Q(7, 10))
    print(i, "uncorrected above 1.31 and corrected first entry below 0.70")
