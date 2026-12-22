# A scalar cap for the 128-mode certificate

For the intrinsic circle of length 2π, the infimum of the areas of its orientable isometric fillings is **strictly greater than 6.196405027085**. This is a computer-assisted lower bound in every genus. It improves the value 6.196401895196 of the [128-mode certificate](../modes128/README.md) by about 3.1 × 10⁻⁶. The sharp comparison with 2π remains open.

In the notes below, "A4" refers to the 128-mode certificate in [modes128](../modes128/), and "A6" to this refinement.

## What changes

The certificate and every test in [modes128](../modes128/) are unchanged. Only the profile cap τ in Theorem 4.1 of [mixture.pdf](../probability/mixture.pdf) is recomputed.

The theorem needs only the scalar inequality 0 ≤ H_b(u) ≤ U − τ at every angle u. Here H_b(u) = ξ(u)\*Pξ(u)/(LB) is the quadratic form of the Toeplitz matrix P along one vector. The 128-mode certificate verified the stronger matrix inequality (N − λ)I − P ⪰ 0. That inequality implies the scalar one, but the converse fails, so the scalar condition allows a larger τ.

For each of the 454 nonempty interval endpoints, [caps.json](caps.json) gives an integer shift m. The verifier proves the degree-127 polynomial inequality G(x) ≤ L(N − m) on the whole closed interval −1 ≤ x ≤ 1. It uses exact Bernstein subdivision in integers, with no rounding. A dyadic witness shows that m + 1 fails, so each shift is the largest integer allowed. The new τ term replaces the old cap term in the total once. The radial action and the angular increment are unchanged.

[NOTE.md](NOTE.md) gives the reduction to the scalar inequality. [CERTIFICATE.md](CERTIFICATE.md) gives the Bernstein proof, the witnesses and the assembly of the total.

## Exact replay

Use Python 3.10 or later and the standard library only. From this directory, run

~~~sh
python3 -B verify_a6.py
~~~

The run takes about 25 minutes. It reads [../modes128/modes128.json.gz](../modes128/modes128.json.gz) and checks its SHA-256. It checks the source digests of the four modules it imports from `modes128`, `profile_fourier` and `degree_one`. It then replays every test of the 128-mode certificate, including both matrix tests for each profile row. Finally it adds the scalar-cap term in place of the old cap term and prints both totals.

Expected output, without the progress lines:

~~~text
A4 decompressed SHA256 b034a72dafd32f9dc1319e48801152c190485f23397fe5133a3bae0d360791ad
Cells 228 L 128 B 1125899906842624
A6 certificate SHA256 e6cc98c96f537f95d7fe96eea35f9174430df8a2bd1bfedc9c9ccdf4e1d9936e
Scalar ranges and integer witnesses 454 empty 2
Bernstein splits 12153 max depth 34
Starting A4 angular, profile, radial and mixture tests
Angular matrices 910 profile matrices 908
Interior mixture tests 3420
Action rows below are floored in units of 10^-18 after exact integration
Original profile action 608226328692621200
Radial action 608227686003880288
Angular increment 95422793009705
Profile increment (A4, removed) 7224723054418
Profile increment (A6, replacement) 7532195538117
Replacement minus removed 307472483699
Combined A4 608330333519944412
Combined A6 = radial + angular + replacement 608330640992428111
Replayed A4 strict area bound 6.196401895196
Verified A6 strict area bound 6.196405027085
~~~

Each combined total is floored after exact summation, so it can exceed the sum of the floored rows above it by one unit.

Two shorter checks:

~~~sh
python3 -B verify_caps.py   # the scalar inequalities only, a few seconds
python3 -B test_caps.py     # negative tests: altered inputs must be rejected
~~~

`make_caps.py` regenerates the shifts from the certificate. The verifier does not trust it.

## Files and checksums

~~~sh
sha256sum --check SHA256SUMS
~~~
