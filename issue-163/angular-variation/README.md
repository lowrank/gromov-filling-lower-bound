# Angular variation and the area of a one-sided systolic minimum

[Paper, 24 pages](angular-variation.pdf) · [Source ZIP](angular-variation-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checks](anc/check.py) · [Checksums](SHA256SUMS)

In a fixed conformal class on a closed connected nonorientable surface, minimize area subject to length at least π on each orientation-reversing loop. Assume the limiting log length factor has two weak derivatives in Lᵖ for some p greater than one. Use the probability of shortest loops whose normalized mean arclength is normalized area, constructed in Section 2.

## What the count measures

At each typical point, count the intervals of tangent lines omitted by that loop law. Ignore angular null sets and merge adjacent intervals. Equivalently, take half the distributional total variation around the line circle of the indicator of positive angular density. The count is zero for a full circle. It can be infinite. The total width of the intervals and their count measure different properties.

## Results

* **Theorem 1.1** proves uniformity of the angular probability and area at least 2π under curvature at most 4 and a finite area mean of the count. The inequality is strict for nonorientable genus at least two. The argument permits unbounded negative curvature and requires no smoothness off a prescribed exceptional set or continuous geodesic flow.
* **Theorem 1.2 and Proposition 15.1** localize the count condition. A smaller minimum under this curvature and Sobolev assumption would require an admissible geodesic segment of length π/2 in the returning state support. Every neighborhood of each of its states would have infinite integral of the number of missing intervals meeting that angular neighborhood.
* **Theorem 1.3** gives alternatives involving the positive curvature integral or the diameter of the set where negative curvature is locally unbounded. Its weighted count hypothesis is automatic under the finite mean assumption when curvature is bounded above.

## Main argument

Sections 9 and 10 recover a rational function of the angle on each set of fixed degree and differentiate an invariant scalar along almost every trajectory. The angular derivative along returning loops is an antiperiodic Jacobi field. After taking its absolute value the zeros contribute a positive term. The missing variation is a nonnegative Jacobi field and its corresponding curvature integral vanishes by stationarity. Both variations count the same poles in the limit. Section 12 uses the fourth Fourier coefficient to rule out concentration of all the mass on loops with unbounded curvature integrals. Section 14 treats the level count when the gaps are infinite in number.

The assumptions remain additional in the reduction from orientable fillings. The unrestricted lower bound remains strictly above 6.224444164378.

## Reproduction

Extract the ZIP and run these commands with Python 3, SymPy and TeX Live installed.

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The ZIP contains main.tex, references.bib and anc/check.py. The checks cover local algebra and exact examples of polynomial reconstruction and of the circle moment matrices. The proof is analytic and has no Lean verification. To verify a checkout of this directory run the following command.

~~~sh
sha256sum --check SHA256SUMS
~~~
