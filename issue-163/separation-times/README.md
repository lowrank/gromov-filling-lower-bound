# The spacing of first separations at a one-sided systolic minimum

[Paper, 38 pages](separation-times.pdf) · [Source ZIP](separation-times-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checker](anc/check.py) · [Checksums](SHA256SUMS)

Consider a closed connected nonorientable surface. Minimize area in a fixed conformal class, requiring length at least π for every orientation-reversing loop. Assume that the logarithm of the limiting length factor has two weak derivatives in Lᵖ for some p greater than one and that curvature is bounded above by B with 1 < B < 4. Use the limiting metric to measure distances.

## Sufficient conditions for area 2π

Write T = π − π/√B. Let Z be the closed set of points at which the negative part of curvature is essentially unbounded in every neighborhood. Each of the following conditions suffices for the projective plane and area 2π.

* The negative part of curvature is essentially bounded on one ball of radius greater than T/2. A radius of π/4 always suffices.
* The diameter of Z is less than π/3.
* Each shortest orientation-reversing loop has an arc longer than T disjoint from Z.
* The product Z × Z has finite one-dimensional Hausdorff measure. This covers countable Z and, for example, sets covered by O(1/√r) balls of radius r along some sequence tending to zero.

The first three criteria are Theorem 1.1. Theorem 17.1 gives a more localized version of the last criterion. No bound on the number of missing angular intervals or on the angular density is assumed.

## What forces these criteria

A first separation means that two admissible trajectories at the same position and direction disagree arbitrarily soon in the specified time direction. Theorem 1.2 shows that in the nonuniform case a shortest loop through almost every point has unambiguous states on the boundary of the returning support, yet every arc of length T meets the closure of both the forward and the backward first separations.

Proposition 13.1 gives a strict order for the cotangent integral at the moving endpoint of an ordered family of arcs, even when the direction at the fixed endpoint does not change. A positive local maximum of the excess length forces a joining state in the returning support. Proposition 14.3 then finds two actual first separations at distinct phases on one nearby shortest return. The limiting forward time between the two phases is at least 2π/√B − π in the sense of a lower limit. The opposite interval may shrink.

Theorem 16.1 tests the first Dirichlet eigenvalue on the complementary arc with a continuous upper bound for curvature. Sections 17–21 use pairs of visits to Z to control the mean number of missing intervals, and include the angular variation proof in full.

In the general problem the actual separation points project to an area-null set under the stated hypotheses, but their closure could still meet the spacing requirement. The Sobolev and curvature hypotheses also remain additional in the reduction from arbitrary orientable fillings. The unrestricted orientable bound is unchanged at strictly above 6.224444164378.

## Reproduction

Extract the source ZIP and run the following commands with Python 3, SymPy and TeX Live with BibTeX and latexmk.

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The ZIP contains main.tex, references.bib and anc/check.py. The script checks algebraic identities, a singular scalar example, finite circle configurations, a piecewise sine calculation and rational recovery examples. The general proofs are analytic and have not been formally verified. In a checkout of the full directory the following command verifies the six files listed in the manifest.

~~~sh
sha256sum --check SHA256SUMS
~~~
