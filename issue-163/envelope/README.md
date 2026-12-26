# Signed averages, angular scales and circle filling area

The [unconditional bound from the previous paper](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) remains **A > 6.224408145006** for orientable fillings of the intrinsic circle of length 2π, in every genus. This folder studies the loss from averaging gradients. The comparisons below include error terms. The sharp inequality remains open.

[Main paper](envelope.pdf) · [Full archive](../envelope.zip) · [Discussion on issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## The signed error

At a fixed first Fourier radius, compare the mean of the oriented determinants of the gradients with the determinant obtained from one signed average profile. These operations can give different answers. The difference for two angular tests is a Pfaffian divided by the radius. Theorem 1.1 of the [main paper](envelope.pdf) chooses the tests by maximizing over latitude and phase. Only a negative Pfaffian large enough to overcome the unused part of the gradient inequality can contribute positively to the loss.

At 160 positive odd frequencies the two estimates use different smoothing kernels and different errors.

| Paper | Strict estimate | What area at most 6.22441 would require |
| --- | --- | --- |
| [Signed envelope](envelope.pdf) · [TeX](envelope.tex) | A + signed error > 6.241452847481 | Signed error > 0.017042 and weighted root mean square gradient residual > 0.052 |
| [Clairaut comparison](clairaut.pdf) · [TeX](clairaut.tex) | A + π times the variation norm in Theorem 5.1 of the main paper > 6.241791815380 | Variation norm > 0.0055328 |

Both boundary comparisons tend to 2π along the sequences specified in the papers. Controlling their errors for unrestricted fillings is the missing step.

## What couples the levels

- Section 4 of the main paper gives a sufficient condition involving projections of two fields in the Hilbert space on each level. It allows the averaged matrix to have rank four.
- Theorem 5.1 relates the discrepancy of determinants to the radial derivative of one correlation of profiles with gradients and the simultaneous angular derivative of another. It includes critical points. For opposite Fourier frequencies the angular term vanishes.
- Theorem 5.3 gives the exact convolution law and a contraction under Poisson smoothing. All polynomial approximate identities give the same limiting cost for a fixed profile family and coordinates. The contraction controls the passage to coarser scales.
- Theorem 6.1 exhibits smooth isometric disk fillings with areas tending to 2π. With just the first and third odd modes after smoothing, both the positive and negative contributions to the signed error become arbitrarily large. The profiles in the example are separately 1-Lipschitz extensions of the prescribed boundary trace. The example leaves open estimates that use the canonical distance differences or select different coordinates.

## The extra constraint for canonical distances

[Shortest paths and the first Fourier map](fan.pdf) · [TeX](fan.tex) · [Checker](check_fan.py)

Use the actual distances to the marked boundary. At almost every interior point, distinct initial directions of shortest paths to a finite list of targets follow the cyclic boundary order with at most 4g broken adjacencies in genus g. This implies that on a disk the canonical first Fourier map has nonnegative Jacobian almost everywhere. Thus the folding construction in the main paper cannot use these canonical profiles on disks.

Let p(x) be the chance that three independent uniform targets on the circle have the opposite cyclic order from their three initial directions at x. Count ties as zero. If p vanishes almost everywhere, then A ≥ 2π in any genus. More quantitatively, area at most 6.22441 requires g times the area where p is positive to exceed 0.09232. The area average of p must exceed 1.0874 × 10⁻⁷. Section 4 gives a separate necessary condition on jumps between two minimizing directions to a common target, obtained as a limit under angular Poisson smoothing.

## Companion results

[Signed angular averages and a rank obstruction](coupling.pdf) · [TeX](coupling.tex) gives the three-label ellipse estimate, a formula using two independent samples on a level, an optimal skew matrix completion in a Hilbert norm, and an unshifted version allowing singular radii. Its basic endpoint comparison is improved in [the Clairaut paper](clairaut.pdf) by testing every boundary separation.

[Local minimality at fixed integer multiplicity](multiple_caps.pdf) · [TeX](multiple_caps.tex) extends the [earlier degree-one cap result](https://github.com/lowrank/gromov-filling-lower-bound/blob/da29854ae233b4cde673f100f0700e9ac369c578/issue-163/degree_one/caps.pdf). It works for any fixed positive integer boundary multiplicity with arbitrary genus, folds and cancelling seams. The neighborhood depends on the cap and multiplicity. In particular, rational profile fillings with a fixed round outer collar, converging to the cap as specified in Corollary 2 and saving parameter area, require unbounded denominators.

## Reproduction

From the extracted envelope folder use Python 3.10 or later. The programs use only the standard library.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_envelope.py
python3 -B check_folds.py
python3 -B check_fan.py
python3 -B check_clairaut.py
python3 -B check_coupling.py
~~~

The [envelope checker](check_envelope.py) bounds a positive binomial series using integers, with an exact rational coefficient in the potential. Its source is also embedded in the main PDF. The [disk checker](check_folds.py) verifies the scalar estimates for all integers k at least 512 using their worst endpoint. It imports the rational bounds on π from the first program. The [Clairaut checker](check_clairaut.py) and [endpoint checker](check_coupling.py) use integer autocorrelations and rational arithmetic. The [shortest path checker](check_fan.py) verifies the three scalar thresholds and tests the counting of broken adjacencies and reversed triples on all 46,232 cyclic orders of sizes three through nine. The proof for all sizes is analytic. These computations verify the stated numerical comparisons. The geometric proofs are analytic and have no Lean formalization.

Run [make_pdfs.sh](make_pdfs.sh) from this folder to rebuild the five manuscripts with a TeX installation including the New TX fonts, latexmk and pdfdetach. Verify the distributed checksums before rebuilding because PDF timestamps can change.
