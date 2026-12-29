# Pairing bit changes in square fillings of a circle

[Paper](bit-paths.pdf) · [Source ZIP](bit-paths-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

In a reduced sorting, select reversals on 8rᵢ positions and use the specified subdivisions of the 54-square two-turn filling. Allow every square in the subcube of each remaining reversal. Let R = ∑ rᵢ² and let s be the largest selected scale.

* Theorem 1.1 gives at least max{R/64, s²/8, 4s} outside squares in every filling modulo two. It gives the same lower bound on outside mass for every odd integral filling and on the cost of splitting the two-turn chain. The estimate allows arbitrary overlaps compatible with the sorting.
* Theorem 10.3 gives 4R as a lower bound for the sum of weighted minimum cuts. Two parity cochains use disjoint sets of directions. Each forces a disagreement between endpoints of a path through the outside squares. The Lipschitz extension constant enters once in the comparison with area.
* Proposition 14.4 uses a common threshold on all grids and gives the 4s term. Section 14 also gives a refinement that sums bounds over components.
* Proposition 15.1 proves that on the original eight-position example the least cut sum among fillings minimizing the number of outside squares is 28. The minimum outside count is four, so even choosing a minimizer cannot give a general cut budget of four times the outside count.

The coefficient of R in the unrestricted sorting estimate improves from 9/32768 to 1/64. Earlier estimates are stronger under several additional assumptions, including disjoint blocks and blocks admitting two common cuts in the required proportions. The sharp orientable circle filling problem remains open. These proofs have not been formalized in Lean.

## Reproduction

Use Python 3.10 or later with the standard library, pdfLaTeX, BibTeX and the newtx fonts. From the extracted archive run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

All finite inputs are in the paper. The checker verifies the square list, hull contacts, the two parity cochains, all context comparisons, cycle counts, directions for rounding, the integral split and the cut obstruction by integer and rational calculations.

It also tests the rank estimates on the 768 adjacent sortings on five positions and on two overlapping steps, checks examples of half-integral variation, rim and interval estimates, and reconstructs the subdivisions at scales 1, 2, 3, 4 and 6. The general results follow from the arguments in the paper.
