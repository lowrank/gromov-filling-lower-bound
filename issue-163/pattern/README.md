# Holomorphic moments and angular transport for circle fillings

For the intrinsic circle of length 2π, the infimum of the areas of compact orientable Riemannian fillings is **strictly greater than 6.224440020976** in arbitrary genus. The hemisphere has area 2π. The remaining gap is about 0.05874529. The proof is computer-assisted. It has not been formalized in Lean.

[Complete proof and embedded verifier](filling.pdf) · [TeX](filling.tex) · [All five papers, sources and code](../pattern.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## The unrestricted result

The third Fourier coefficient, rotated into the frame of the first and divided by its modulus, traces curves on each regular Fourier level. Integrating a holomorphic differential around such curves gives zero. Proposition 3.1 formulates this for almost every level of a Lipschitz map and gives the integer winding constraint. The calculation uses the two multipliers 1 and Z with radial coefficients. Harmonicity allows a matrix test on the boundary of a polygon before elimination.

| Comparison | Subdivisions per old cell | Polygon sides | Strict lower bound |
|---|---:|---:|---:|
| [Previous certificate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) | 2 | 256 | 6.224408145006 |
| Both multipliers, previous disks | 2 | 256 | 6.224420804236 |
| Both multipliers, disks adapted within cells | 32 | 240 | 6.224440020976 |

All three rows share the base angular weights, 160 odd frequencies, 144 original radial cells and the mixed and diagonal corrections. The last two rows retune the radial multipliers. No optimality of the earlier multipliers is assumed. Section 9 gives a dual characterization for the full family of polynomial tests. The integrality constraint on winding is unused in the numerical bound.

## What the trial directions reveal

[Angular transport, a sharp dilation test and the filling area of the circle](transport.pdf) · [TeX](transport.tex) · [Figure](momentum.pdf)

1. At a fixed momentum p, maximize the drop of a profile minus p times the interval length. At positive maxima both endpoints have the same angular slope. The width of a horizontal section of the convex hull of the gradients bounds the radial change of that maximum.
2. For prescribed ellipses the resulting test is necessary and sufficient for existence of a compatible profile. Theorem 4.1 uses a probability law and Abel inversion to show that equality in rotational area forces the round hemisphere without a symmetry or monotonicity assumption on the profile.
3. Theorem 5.1 applies the test to the earlier trial directions. The least common dilation is strictly between 1.028637535422 and 1.028637535423. Total area alone would require about 1.01914. The unique optimal test uses momentum 0.810882941489… and starts at Fourier radius 0.733487587445… on this table.
4. For **every** actual filling, Theorem 6.1 forces a combined discrepancy greater than 0.087462753206 in angular drop. It counts the initial drop, singular radial variation and excess horizontal widths. This quantity has different units from an area gain.

The open problem is to recover area from these discrepancies. Formula (2.2) splits the loss exactly for smooth auxiliary coordinates. One term measures variation of two covectors along a level after normalization. Two nonnegative terms work in the opposite direction. They measure how much of the enclosing ellipse the gradient hull misses and how much of its width is unused by the maximizing labels. Formula (2.6) gives a sufficient comparison using the first of these two terms.

## Three complementary geometric criteria

* [An open semicircle of continuous minimizing directions](semicircle.pdf) · [TeX](semicircle.tex). The sharp inequality holds if at almost every point either the jumps of the raw minimizing direction are confined to some closed semicircle or the canonical distance difference is continuously differentiable in its label. The semicircle can vary. In arbitrary genus an area at most 6.22445 would require the jump condition to fail on area greater than 0.00043767.
* [Stopping the angular descent in circle fillings](stops.pdf) · [TeX](stops.tex). A single threshold chosen separately at each point suffices if the longest maximizing interval there has at least the spherical length. Under the weaker quarter-circle length condition, only short intervals over points of multiplicity one can contribute a deficit.
* [Pairs of gradients in the filling area inequality](midpoints.pdf) · [TeX](midpoints.tex). A chord inequality controls turning of the midpoints of paired gradients. It also gives a finite polygon comparison and an example of positive signed drift near the sharp area.

These are sufficient conditions and necessary tests for a counterexample. The general bound of 2π is open here.

## Reproduction

Use Python 3.10 or later with the standard library and assertions enabled. From this directory run

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_semicircle.py
python3 -B check_midpoints.py
cd supplement
python3 -B check_transport.py
python3 -B check_harmonic.py 4
~~~

The first two Python programs check auxiliary algebra and constants. The third encloses the Fourier moments, proves uniqueness by tangent and chord bounds, and verifies the trial quantities. The last program reconstructs all 288 endpoint bounds from the input, checks both new certificates, compares every cubic coefficient and prints the strict lower integers 6224420804236 and 6224440020976 in units of 10⁻¹². It may take several minutes. The worker count is optional. The proof uses no floating-point optimizer or precomputed inverse matrices.

The first two articles each carry their own verifier.zip attachment. Extract it with a PDF reader or pdfdetach and work in the extracted supplement directory. The chart can be regenerated with python3 -B plot_transport.py using NumPy and Matplotlib. It has no role in the verification. Run bash make_pdfs.sh from this directory to rebuild the articles with latexmk, pdfLaTeX, zip and pdfdetach. The script checks the final logs and compares each attachment to the file embedded.
