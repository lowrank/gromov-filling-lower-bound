# Branching over a null set at a one-sided systolic minimum

[Paper, 27 pages](null-projection.pdf) · [Source ZIP](null-projection-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Symbolic checks](anc/check.py) · [Checksums](SHA256SUMS)

Minimize area in one conformal class on a closed connected nonorientable surface, with length at least π for all orientation-reversing loops. We assume the logarithm of the limiting length factor has two weak derivatives in Lᵖ for some p greater than one, and curvature has essential supremum strictly below 4. An extremal law samples shortest loops with mean normalized arclength equal to normalized area.

## Results

* **Theorem 1.1** places all ambiguous directions in the returning support K over a single set of base points of area zero. At almost every point, every direction in K has a unique complete admissible path. This includes directions on the boundary of K.
* **Theorem 1.2** gives the projective plane and area 2π if the number of missing angular intervals is essentially bounded on one nonempty open disk. Otherwise, in the nonuniform case, that count is infinite on a dense countable intersection of open sets for the continuous version of the angular law. A residual set can have zero area.
* **Theorem 1.3** gives a separate criterion allowing infinitely many intervals. A weak L² bound for the angular density g in position and angle together over one disk suffices. In the nonuniform case, on every disk V, the integrals of g raised to the power 2−ε over the states above V, multiplied by ε, tend to infinity as ε decreases to zero.
* **Corollary 14.1** estimates the failure of return after time π on the missing directions. The displacement is measured after applying the inverse deck involution. At large values of the conserved cotangent integral, its mean displacement divided by the inverse level would have to diverge. A linear bound in angular distance to K with an area-integrable coefficient over one disk gives rigidity.

## Proof guide

Sections 2–7 give the extremal law, the angular transform and absolute continuity. Sections 8–12 study ordered geodesic arcs and the variations of returning loops. A positive-measure family of splits would force a normal variation with two zero endpoint values on an interval that also carries a Jacobi field bounded below by one. Section 13 uses the sign of the angular integral and counts intersections. Section 14 uses an odd test on its two tails. The weak limits of the two positive parts could charge an exceptional set in the base. The signed Fourier coefficients have absolutely continuous projections, so that part cannot contribute to their difference.

The Sobolev and strict curvature assumptions have not been deduced for general orientable fillings. The two local criteria are additional sufficient conditions. The unrestricted lower bound for orientable isometric fillings remains strictly above 6.224444164378.

## Reproduction

Extract the ZIP and use Python 3 with SymPy and TeX Live with latexmk and BibTeX.

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The source ZIP contains main.tex, references.bib and anc/check.py. The script verifies the sine comparison formulas, the normal change of variables, a scalar Jacobi example, the odd and even kernel identities, the scaling of the moments and the intersection constant. The mathematical arguments are in the paper. There is no formal verification. In a checkout of the full directory verify all six files listed in the manifest with

~~~sh
sha256sum --check SHA256SUMS
~~~
