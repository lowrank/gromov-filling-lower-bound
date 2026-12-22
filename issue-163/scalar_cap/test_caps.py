"""Positive controls and rejection cases for the A6 scalar verifier."""

from fractions import Fraction as Q
import json
from math import comb
import unittest
from unittest.mock import patch

from scalar import (
    CERTIFICATE,
    DEGREE,
    L,
    MAX_DEPTH,
    bisect,
    chebyshev_value,
    initial,
    load_candidate,
)
from verify_caps import check_conversion, check_endpoint, records


def toy(cap, constant, frequency, weight):
    row = [cap, constant] + [0] * DEGREE
    row[1 + frequency] = weight
    return row


class ScalarTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = load_candidate()["profile"]
        cls.raw = CERTIFICATE.read_bytes()
        cls.packet = records(cls.raw)

    def test_real_controls(self):
        for index in (0, 1, 2, 128, 321, 454, 455):
            with self.subTest(index=index):
                result = check_endpoint((index, self.rows[index], self.packet[index]))
                self.assertEqual(result[0], self.packet[index][0] if index >= 2 else 0)

    def test_tight_closed_endpoints(self):
        # 200 +/- 127 x reaches the upper integer 327 at one endpoint.
        for sign, pos in ((-1, 0), (1, 1)):
            self.assertEqual(
                check_endpoint((2, toy(330, 200, 1, 64 * sign), [3, pos, 0]))[0], 3
            )

    def test_either_endpoint_overflows(self):
        # The dyadic witness at x=+/-1/2 passes. The far endpoint violates.
        for sign, pos in ((-1, 1), (1, 3)):
            with self.assertRaisesRegex(ArithmeticError, "endpoint outside"):
                check_endpoint((2, toy(6, 4, 1, sign), [1, pos, 2]))

    def test_peak_between_all_conversion_nodes(self):
        # P(x) = 500 - (63*159/32) T_2(x), using x=2t-1 here.
        # At x=0 its value is 813+1/32. None of the 128 grid nodes see it.
        row = toy(814, 500, 2, -159)
        for h in range(L):
            num, den = chebyshev_value(row, 2 * h - DEGREE, DEGREE)
            self.assertTrue(0 <= num <= 813 * L * den)
        num, den = chebyshev_value(row, 0, 1)
        self.assertEqual(Q(num, L * den), 813 + Q(1, 32))
        # At t=129/256 the lower witness still passes the proposed range.
        with self.assertRaisesRegex(ArithmeticError, "endpoint outside.*depth 1"):
            check_endpoint((2, row, [1, 129, 8]))

    def test_interior_negative(self):
        # Both ends are below 3 and above 2, but P(1/2) < 0.
        with self.assertRaisesRegex(ArithmeticError, "endpoint outside.*depth 1"):
            check_endpoint((2, toy(4, 1, 2, 1), [1, 1, 0]))

    def test_shift_must_be_optimal(self):
        i = 128
        m, k, d = self.packet[i]
        self.assertTrue(0 < m < self.rows[i][0])
        for fault in (-1, 1):
            with self.assertRaisesRegex(ArithmeticError, "shift is false"):
                check_endpoint((i, self.rows[i], [m + fault, k, d]))

    def test_perturbed_source_entry(self):
        row = self.rows[321].copy()
        row[1] += 1
        with self.assertRaisesRegex(ArithmeticError, "shift is false"):
            check_endpoint((321, row, self.packet[321]))

    def test_budget_exhaustion_rejects(self):
        # 4+T_127 lies in [3,5], but its initial control polygon does not.
        with patch("verify_caps.MAX_DEPTH", 0):
            with self.assertRaisesRegex(ArithmeticError, "unresolved range"):
                check_endpoint((2, toy(6, 4, DEGREE, 64), [1, 1, 0]))

    def test_bad_records(self):
        i = 128
        m, k, d = self.packet[i]
        for rec in (
            None,
            [m, k],
            [False, k, d],
            [-1, k, d],
            [self.rows[i][0] + 1, k, d],
            [m, -1, d],
            [m, (1 << d) + 1, d],
            [m, k, MAX_DEPTH + 1],
            [m, k, -1],
        ):
            with self.subTest(rec=rec), self.assertRaises(ArithmeticError):
                check_endpoint((i, self.rows[i], rec))
        with self.assertRaisesRegex(ArithmeticError, "cell zero"):
            check_endpoint((1, [], [0, 0, 0]))

    def test_bad_metadata(self):
        data = json.loads(self.raw)
        for change in (
            {"L": True},
            {"B": 1},
            {"source_sha256": "bad"},
            {"endpoints": self.packet[:-1]},
            {"extra": 1},
        ):
            with self.assertRaises(ArithmeticError):
                records(json.dumps(dict(data, **change)))
        with self.assertRaisesRegex(ArithmeticError, "duplicate key"):
            records(b'{"B": 1, "B": 2}')

    def test_faulty_conversion(self):
        den, coeffs = initial(self.rows[321])
        coeffs[64] += 1
        with self.assertRaisesRegex(ArithmeticError, "basis conversion"):
            check_conversion(self.rows[321], den, coeffs, 321)

    def test_subdivision_interior_identity(self):
        row = self.rows[455]
        den, coeffs = initial(row)
        for side, child in enumerate(bisect(coeffs)):
            for t in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
                # Child parameter t is parent parameter (side+t)/2.
                x = side + t - 1
                num, scale = chebyshev_value(row, x.numerator, x.denominator)
                sample = sum(
                    v * comb(DEGREE, k) * t**k * (1 - t) ** (DEGREE - k)
                    for k, v in enumerate(child)
                )
                self.assertEqual(sample / (den << DEGREE), Q(num, L * scale))


if __name__ == "__main__":
    unittest.main(verbosity=2)
