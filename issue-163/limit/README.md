# The limit of the phase comparison for orientable circle fillings

These six papers continue the [reflection comparison on issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8099581766). We work with the intrinsic unit circle and an orientable filling of arbitrary genus. The [unrestricted estimate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) remains **A > 6.224408145006**. The general inequality A ≥ 2π remains open here.

For a point x, let Fₓ(a) be half the difference between the distance to boundary label a+π and the distance to a. The number s is the area where no reflection of the label circle fixes Fₓ. The number sₙ is the area where no common angular shift makes the first n positive odd Fourier coefficients of Fₓ real.

## What tends to the hemisphere

Start with [The scaling limit of a Fourier comparison for filling area](scales.pdf) ([TeX](scales.tex)). For n odd modes the best boundary contribution in the specified kernel family is 2π − (c₀ + o(1))/n with c₀ > 5.50. The earlier tabulated weights have their own limit, described in the final section. At the same time their penalty coefficient grows linearly in n.

Theorem 1.1 determines the best asymptotic loss when all the exceptional areas are bounded by a common s. Optimizing the earlier finite comparison over degree and kernel costs (4√(2/3) + o(1))√s. A periodic triangle wave proves the sharp inequality for the limiting probability law. The unique symmetric optimizer is uniform up to dilation. Corollary 3.3 identifies the rescaled limit of every near-optimal sequence in the stated family. These conclusions concern one explicit comparison. They impose no ceiling on other proofs of the filling inequality.

## Three ways to use more information

1. [A coupled multiplier estimate for circle fillings](coupled.pdf) ([TeX](coupled.tex)) uses both operators on the same projected vector. A variance bound retains part of the rotation derivative. Theorem 1.1 gives A ≥ 2π − 2.781√s − 4.269s and A > 6.25537 − 77.11 s₂₅₆. Thus A ≤ 6.22441 requires s > 0.000419 and s₂₅₆ > 0.000401.
2. [A quantitative phase estimate for orientable circle fillings](quantitative.pdf) ([TeX](quantitative.tex)) replaces the exceptional area by an integrated distance e to reflection symmetry in uniform norm. It gives A ≥ 2π − 205 e^(2/13). The constants in the finite tests are weak. The comparison by a deformation in Section 4 also gives the sharp bound if the two spatial derivatives and the angular derivative span at most two dimensions almost everywhere in the Hilbert space of profiles.
3. [Moving angular intervals in the filling area inequality](arcs.pdf) ([TeX](arcs.tex)) allows asymmetric profiles. Suppose every positive superlevel set of the negative angular derivative is an interval up to null sets. Theorem 5.1 gives a coarea estimate using variation of the maximal absolute slope along the levels of the mean square slope. If the maximal slope is constant on each such level, A ≥ 2π, with equality only on the marked hemisphere. Theorem 1.1 gives a separate signed identity with a nonnegative remainder under local Lipschitz regularity of the maximal slope and integrability of the signed term.

## Two obstructions to arguments from near-minimality

[Breaking reflection symmetry of canonical circle filling profiles](perturbations.pdf) ([TeX](perturbations.tex)) shows that arbitrarily small smooth conformal enlargements can force sₙ = A simultaneously for all n ≥ 2. This holds along minimizing sequences and is also compatible with uniformly vanishing discrepancies in every prescribed sequence of genera. Exact incidence and distance to an incidence set give different information.

[Short cut times on nearly minimal circle fillings](lenses.pdf) ([TeX](lenses.tex)) constructs replacements of any minimizing sequence with vanishing errors in area and marked distances. Almost all Liouville volume then occurs after the first cut along returning rays. Packings of minimizing arcs of any fixed positive minimum length cover a vanishing fraction. This leaves open the possibility of selecting a more regular minimizing sequence. The two obstruction constructions are independent.

## Reproduction

Use Python 3.10 or later and the standard library. In the extracted limit directory run

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_coupled.py
python3 -B check_scales.py
python3 -B check_quantitative.py
~~~

The scripts use integer and rational arithmetic. They verify the polynomial envelope, finite Fourier thresholds, and auxiliary constants. The analytic and geometric arguments are written proofs without Lean formalizations. Each of the three scripts is also attached to the corresponding PDF.

To rebuild in a temporary directory and replace the six PDFs, run the following command with a TeX installation including newtx and embedfile, latexmk, and Poppler pdfdetach.

~~~sh
bash make_pdfs.sh
~~~

The build compares each embedded script to its source. The published checksums describe the distributed copies. A local rebuild can change PDF timestamps and identifiers.
