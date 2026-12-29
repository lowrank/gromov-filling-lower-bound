# Adaptive matchings and face ranges in square fillings

[Paper, 19 pages](face-ranges.pdf) · [Source ZIP](face-ranges-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

Select reversals of sizes 8r in a reduced sorting. On each use the indicated subdivision of the 54-square integral two-turn filling, saving r² squares per turn. Write R for the sum of these savings. The runs may overlap and have different scales. Other steps may be doubled interchanges or free reversals, with all squares of a free subcube allowed.

For a one-turn filling modulo two let C be its outside squares, m their number and Γ their boundary. In an integral split take the first part modulo two. Its m is a lower bound on the number of cancelling pairs used. If all unselected steps are interchanges, a split of mean mass at most n(n−1)/2 uses at most R cancelling pairs.

## Results

* **Theorem 1.1** gives a lower bound of (41265/4096)R on the sum over all outside faces and coordinates of the ranges of the vertex labels, minimized over real cube labels fixing Γ. If the average number of positions varying on the outside faces is at most ten, then m ≥ ⌈(8253/8192)R⌉ > R. The previous sufficient condition imposed a maximum of seven per face. In the new argument a matching can change with the fraction at which a sampled level crosses the side. An alternating bit then costs one in the integral.
* **Theorem 1.2** divides each coordinate range among the reversals that can use it. This gives separate lower bounds for every subset of the selected steps without double counting a shared position.
* **Corollary 1.3** identifies the minimum sum of active ranges with the sum of maximum numbers of face-disjoint chains joining opposite boundary bits, computed separately for each position. **Theorem 11.1** lets us delete sets of faces by comparing distances to pairs of changing edges. When m ≤ R some face still lies on chains for at least eleven positions after deletion. Section 11.3 gives a filling on which the maximum for one position falls from three to one.
* **Proposition 11.2** bounds the largest possible universal coefficient in the moving matching estimate by 11.

The general question of whether these supports admit a split of cost at most R remains open. These results give a necessary condition for such a split. A separate reduction would be needed to treat all orientable fillings.

## Verification

The finite data appear in the paper. The ZIP contains the TeX and BibTeX files and two files in `anc/`. Extract it and use Python 3.10 or later with the standard library, pdfLaTeX, BibTeX, latexmk and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker reconstructs the old complex, verifies the hull tests and checks sample meshes. It derives the 55 tests, verifies the 64 pseudometrics, constructs all 34672 interpolation systems and checks their convex witnesses exactly. It recomputes the 64 matching minima by exhaustive search with prefix lower bounds. The minima sum to 82530 in units of 1/128. It also checks all 16 local patterns, the strict gain on a four-cycle, the ordinary construction used in Proposition 11.2, the deletion distances and both minimum cuts of Section 11.3. No floating point optimizer is required. The proofs for general scales and sortings are in the paper. No Lean formalization is included.
