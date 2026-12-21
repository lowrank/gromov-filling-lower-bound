# Probability and circle filling area

For the intrinsic circle of length 2π, the infimum of the areas of its orientable isometric fillings is **strictly greater than 6.195552004622**. This is a computer-assisted lower bound in every genus. The previous value was 6.194335172737. The sharp comparison with 2π remains open.

[Complete archive](../probability.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## Reading guide

| Manuscript | Main conclusions |
| --- | --- |
| [Shared Fourier moments and interpolation of area bounds](mixture.pdf) · [TeX](mixture.tex) | Proof of the unconditional bound. The two endpoint inequalities apply to the same Fourier moments. Minimizing after averaging retains a nonnegative variance. The calculation also reduces the upper bound on a profile polynomial. The 72 intervals, 76 modes and optimized coefficients are unchanged. |
| [Random paths and the filling area of the circle](paths.pdf) · [TeX](paths.tex) | An exact variational characterization using the directional second moment of random paths. The maximizing law is attained. Sections 3–4 give quantitative restrictions on near minimizers. Section 5 explains when the paths join antipodes. Section 6 gives area descent in a fixed topology, and Section 7 derives a differential equation for the higher moments at exact saturation. |
| [Brownian exit arcs and filling area](brownian.pdf) · [TeX](brownian.tex) | Coarea on random levels of harmonic measure gives a bound sharp on the hemisphere. A log-uniform distribution of scales escapes an obstruction for antipodal laws. Section 5 shows that on some smooth markings even optimizing all endpoint pairs with the fixed level density falls short of 2π. |
| [Random shortest loops in orientable fillings](shortest.pdf) · [TeX](shortest.tex) | The probability that two independent shortest odd loops meet equals an angular integral. A sharp finite moment inequality gives conditional estimates. Examples in every genus show that laws supported on exactly shortest paths can miss almost all the surface. |

Only the first paper and its cited inputs are needed for the new area bound. The three companion papers give analytic results. None of these four manuscripts has been formalized in Lean.

## Exact replay

Use Python 3.10 or later and the standard library. From the unpacked archive root, or from the issue-163 directory in this branch, run

~~~sh
python3 -B probability/verify_all.py 5
~~~

The optional last argument is the worker count. A single worker is sufficient. The verifier checks the original input, its 286 angular and 284 profile matrices, the integrated radial coefficient and the upper bound on π. It then checks the two new increments, including 15 interior matrix tests per interval. The matrix inequalities between nodes follow by convexity, and every gain is integrated exactly. No numerical optimization is required.

Expected output follows.

~~~text
Verified original angular, profile and radial inputs
Intervals 72 interior tests 1080
Angular increment floor in units of 10^-18 111966953446509
Profile increment floor in units of 10^-18 7495237500329
Combined action floor in units of 10^-18 608246895707944049
Strict area bound in units of 10^-12 6195552004622
Verified strict bound 6.195552004622
~~~

The combined floor uses the sum of the two exact increments before rounding. The older radial input is rounded down first. The source of [check_mixture.py](check_mixture.py) is also embedded in the main PDF.

## Optional independent calculation

The second calculation uses NumPy and python-flint. It takes the verified earlier certificate as input. It computes the angular threshold by solving two interval linear systems at each interior node, verifies separately chosen cap shifts by exact integer congruence and integrates by Simpson's formula. Its choices can differ slightly from the integer proof. The script checks the same claimed area bound.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B probability/audit_mixture.py 5
~~~

## Files and checksums

The archive includes the [original angular and profile paper](../profile_fourier/profile_fourier.pdf), its [certificate data](../profile_fourier/supplement/profile72.json.gz) and the [earlier radial correction](../degree_one/radius.pdf). Keep the three directories together when extracting the archive. The earlier papers describe the values proved at those steps. They are preserved in their original form.

~~~sh
(cd probability && sha256sum --check SHA256SUMS)
(cd degree_one && sha256sum --check SHA256SUMS)
(cd profile_fourier && sha256sum --check SHA256SUMS)
~~~

To rebuild the four new PDFs with a TeX installation including the New TX fonts, run the following from the archive root.

~~~sh
cd probability
latexmk -pdf -halt-on-error mixture.tex paths.tex brownian.tex shortest.tex
~~~
