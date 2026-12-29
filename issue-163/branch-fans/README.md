# Branching and curvature concentration at a one-sided systolic minimum

[Paper, 24 pages](branch-fans.pdf) · [Source ZIP](branch-fans-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact and symbolic checks](anc/check.py) · [Checksums](SHA256SUMS)

Fix a conformal class on a closed connected nonorientable surface. Minimize area subject to length at least π for each orientation-reversing loop. The limiting log length factor is assumed to have two weak derivatives in Lᵖ for some p greater than one. Curvature, diameter and angles refer to the limiting metric.

## Results

* **Theorem 1.1** gives the projective plane and area 2π when curvature is at most 4 and the log length factor is smooth outside a closed countable set. No comparison of ball averages of negative curvature is required. For any finite positive upper bound B, the same conclusion holds when the set where negative curvature is essentially unbounded in every neighborhood has diameter less than π/√B, still under the smoothness assumption off a closed countable set.
* **Theorem 1.2** compares two weighted integrals of the curvature deficit on complementary halves of a period. If the total deficit from 4 diverges, each of the two limiting concentrations carries a fraction at least 0.30518346. The optimal fraction for scalar antiperiodic equations is specified by (1.3). The estimate at finite total mass is (10.8). Sharpness on a surface is open.
* **Theorem 9.1 and Corollary 9.2** require only the Sobolev assumption on the log factor. The integrated curvature of the region swept out by sampled returning lines through almost every point equals twice their angular width. The formula works separately on each range of the angular density. The area is at least twice the mean angular width, with corrections for its variance and for the negative curvature required outside the region.
* **Lemma 11.1 and Section 12** handle limiting trajectories, including those through accumulation points of the singular set. The key conclusion is that ambiguous returning states project to a set of area zero. Section 13 uses the sign of the conserved angular function near an open patch of the boundary of the returning directions.

The regularity and geometric hypotheses in Theorem 1.1 remain additional assumptions in the reduction from orientable fillings. The unrestricted lower bound remains strictly above 6.224444164378.

## Reproduction

From the extracted ZIP run the following commands with Python 3, SymPy and TeX Live installed.

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker verifies the rational enclosures for the constants, the changes of variables, the transfer matrices, and local differential identities. The mathematical arguments are in the paper. There is no Lean verification. The ZIP contains only main.tex, references.bib and anc/check.py. To verify a checkout of this directory, run the following command.

~~~sh
sha256sum --check SHA256SUMS
~~~
