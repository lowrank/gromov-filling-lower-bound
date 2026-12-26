# Reflection of boundary distance profiles

[Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Main proof](reflection.pdf) · [Four papers with TeX and checks](../phase.zip)

For orientable isometric fillings of the intrinsic circle of length 2π the [unrestricted lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) remains **A > 6.224408145006**. This collection proves sharp comparisons under additional hypotheses and gives necessary conditions for an area deficit. All four papers allow arbitrary orientable genus.

## Main result

For each point x let Fₓ(a) be half the distance to boundary label a+π minus half the distance to a. At each x ask whether there is an angle θ for which Fₓ(θ+u) equals Fₓ(θ−u) for every u. The angle may change with x, and no continuous choice is required.

- If this holds outside a region of area s, then A ≥ 2π − 3.57√s.
- If the area integral of the uniform distance to the nearest reflected profile tends to zero along a sequence, the lower limit of the areas is at least 2π. The genera may vary. The uniform distance is half the minimum over θ of the largest discrepancy in the reflection identity.
- It suffices for a conditional improvement to control finitely many phases. Use the ordinary boundary label, with cₖ equal to twice the average of Fₓ(a) exp(ika). Let sₙ be the area where no common shift θ makes exp(−ikθ)cₖ real for k = 1, 3, …, 2n−1. Signs and amplitudes may vary. Corollary 5.1 proves the following strict lower bounds.

| n | Lower bound for A |
|---:|---:|
| 128 | 6.230516 − 57 s₁₂₈ |
| 160 | 6.241172 − 71 s₁₆₀ |
| 256 | 6.257047 − 113 s₂₅₆ |
| 512 | 6.270170 − 225 s₅₁₂ |

These constants apply also to the lower limit along a sequence whose integrated discrepancy of the indicated phases tends to zero, with the penalty omitted. The compactness argument supplies no explicit rate for this latter statement. It is open whether the required control holds on arbitrary fillings.

## Reading guide

1. [Reflection and circle filling area](reflection.pdf) · [TeX](reflection.tex) · [Checker](check_reflection.py). A maximum over all pairs of labels gives a potential that measures the cost of rotating a profile. The proof pairs it with a differential measuring rotation. Section 4 uses signed areas in the space of angular polynomials to handle approximate symmetry without assuming convergence of derivatives. Section 6 explains why arbitrary pointwise gradient tests can make a whole class of weighted versions of this differential arbitrarily large.
2. [Crossings before the cut](prefixes.pdf) · [TeX](prefixes.tex) · [Checker](check_prefixes.py). Assign weights to minimizing geodesic segments so their time occupation is bounded by Liouville measure. If A ≤ 6.22441, segments of length at least π must leave more than 9.5248% of total phase volume unoccupied. Theorem 1.1 also gives the sharp area comparison in the limit if both the fraction of travel after the cut and the fraction of all vectors that are trapped and fail to minimize through time π tend to zero.
3. [Antipodal rays and the spherical projection](collar.pdf) · [TeX](collar.tex) · [Checker](check_collar.py). For canonical profiles the limiting Jacobian at the boundary is at most one, and its loss controls a weighted sum of all the angular errors in the [spherical frame](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8098730838). Proposition 6.1 constructs smooth disks converging to the round hemisphere where the third, fifth and seventh errors have asymptotically equal magnitudes almost everywhere. The collar width cannot be made uniform by this argument.
4. [Coincidences of a disk projection](coincidences.pdf) · [TeX](coincidences.tex) · [Checker](check_coincidences.py). For a smooth degree-one projection satisfying the stated regularity conditions, the entire possible deficit is bounded by an integral over distinct points with the same image. For Lipschitz maps Section 3 gives a regularized comparison and states extra conditions for passage to a fiber formula. Sections 5 and 6 give cancellation criteria using derivatives of differences between sheets and the signed count of sheets above each level.

## Verification

In the extracted phase directory use Python 3.10 or later with its standard library.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_reflection.py
python3 -B check_prefixes.py
python3 -B check_collar.py
python3 -B check_coincidences.py
~~~

The programs verify scalar inequalities, finite Fourier estimates and algebraic examples. The geometric and compactness proofs are in the papers. They have not been formalized in Lean.

Run [make_pdfs.sh](make_pdfs.sh) with Bash, latexmk, TeX including New TX fonts, and pdfdetach to rebuild. It compares each embedded checker with its source byte for byte. Check the published hashes before rebuilding because PDF timestamps may change.
