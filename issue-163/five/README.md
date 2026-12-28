# A five-point test for the filling area of the circle and a conformal criterion independent of genus

[Paper, 8 pages](five.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](five-source.zip) · [Checks](anc/check.py)

## Results

Draw five independent points from normalized area on the orientation double. Truncate the distance at π. For each pair take half the sum of π and the truncated distance, minus half the truncated distance to the deck image of the other point. The cosine of this angle is the corresponding matrix entry.

- Theorem 1.1 gives a universal positive lower bound on the expected score in (1.3) for every admissible nonround closed surface of odd Euler genus and area at most 2π. It also applies to the limiting distance and probability in a fixed conformal class of odd Euler genus at least three if its area infimum is at most 2π. The score tests the negative part of a three-point determinant and the absolute values of the four- and five-point determinants.
- Lemma 2.1 reconstructs a map to the sphere from small mean error. Sections 3 and 4 turn the large-subset estimate into a comparison on the whole double, using the local antipodal comparison cited there. A degree-one holomorphic map rules out equality of the infimum in positive genus.
- Theorem 1.2 proves a strict lower bound above 2π for the conformal infimum if an invariant open subset of the sphere containing almost all great circles embeds equivariantly with small mean distortion. The complement can have arbitrary topology. Corollary 5.1 consequently excludes a sufficiently short one-sided hyperbolic geodesic in any putative smaller class.

The thresholds are existential. Estimating the five-point statistic at a general hypothetical minimum remains open.

## Reproduction

Extract the source ZIP in a fresh directory. With TeX Live, latexmk, Python 3 and SymPy run

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~

The script checks the determinant identities, the ten-point example and the conformal collar coordinate. It includes functions to compute the matrix and score. The analysis and topological arguments are in the paper. In this directory use `sha256sum -c SHA256SUMS` to check the release.
