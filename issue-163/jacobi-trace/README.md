# Antiperiodic Jacobi fields and curvature at a one-sided systolic minimum

[Paper, 22 pages](jacobi-trace.pdf) · [Source ZIP](jacobi-trace-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checks](anc/check.py)

Fix a conformal class on a closed connected nonorientable surface. Minimize area subject to length at least π for every orientation-reversing loop. We assume that the logarithm of the limiting length factor belongs to the Sobolev space with two weak derivatives in Lᵖ for some p greater than one. The curvature is that of the limiting metric.

## Main conclusions

* **Theorem 1.1** gives the full return matrix −I for the normal Jacobi equation on almost every loop sampled with uniform area occupation. At nonorientable genus at least three and area at most 2π the essential supremum of curvature exceeds 2.804967125. The threshold rises to 4 with genus.
* **Lemma 10.1** shows that when curvature is at most 4, the squared integral of the deficit from 4 minus the squared modulus of its unnormalized fourth Fourier coefficient is at most 192 on almost every sampled loop. Formula (10.3) bounds the integral outside neighborhoods of two phases π/2 apart. Sections 9 and 10 give sharp examples for the scalar equations. No sharpness statement for surface metrics is intended.
* **Theorem 1.2** forces the projective plane and minimum area 2π under the upper bound 4 if the ball average of one plus negative curvature is at most a constant times the local essential infimum times the square of log(e/r). This includes inverse powers of distance to a smooth curve with exponent strictly between zero and one.
* **Theorem 1.3** allows an integral bound on positive curvature along almost every sampled loop, using one plus absolute curvature in the ball comparison. **Theorem 1.4** gives a necessary summability condition localized to a single shortest loop if rigidity fails under either curvature bound.
* Section 14 explains the implication for geodesic branching along a logarithmic singularity.

The closed variational problem is motivated by the filling area of the circle. The general construction controls one weak derivative of the limiting factor in L². The required regularity, upper bound and spatial comparison have not been obtained for all minima. The unrestricted lower bound for orientable isometric fillings remains strictly above 6.224444164378.

## Verification

In the repository directory run `sha256sum --check SHA256SUMS`. Extract the source ZIP and use a TeX Live installation with latexmk, BibTeX, amsart and newtx. For the checker use Python 3 with SymPy and assertions enabled.

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker proves a rational enclosure of the genus-three threshold and verifies identities for the Green kernel, the Jacobi fields, the Fourier coefficient, the three scalar examples and the local log factor. The analysis is given in the paper. There is no Lean formalization.
