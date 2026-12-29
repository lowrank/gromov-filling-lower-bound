# Random rounding on level cycles in square fillings

[Paper, 23 pages](rounded-cycles.pdf) · [Source ZIP](rounded-cycles-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

Select reversals of sizes 8r in a reduced sorting. On each use the indicated subdivision of the 54-square integral two-turn filling, saving r² squares per turn. Write R for the sum of these savings. The runs may overlap and have different scales. Other steps may be doubled interchanges or free reversals, with all squares of a free subcube allowed.

For a one-turn filling modulo two let C be its outside squares, m their number and Γ their boundary. In an integral split take the first part modulo two. Its m is a lower bound on the number of cancelling pairs used. If all unselected steps are interchanges, a split of mean mass at most n(n−1)/2 uses at most R cancelling pairs.

## Results

* **Theorem 1.1** gives Q(Γ) ≥ (41265/4096)R. For each bit, pair the edges of Γ changing that bit. The price of a pair is the average of the two height distances between endpoints with the same bit. Q sums the minimum prices over the bits. It is bounded above by half the total variation of any real cube labelling fixing Γ, with sides counted by incidence. If all side lengths in one such labelling are at most five in the sum norm, then m ≥ (8253/8192)R.
* **Theorem 1.2** gives m ≥ (8253/8192)R whenever every outside square varies in at most seven positions. It also quantifies the necessary contribution from squares varying in eight or more positions when m ≤ R. The proof joins two squares along a seven-bit side and charges at most 18 to the remaining six sides together.
* **Theorem 1.3** gives m ≥ (41265/524288)R for arbitrary outside squares, improving the joint estimate 7R/128. This carries over to the outside mass of every odd integral filling and to the cost of splitting.
* **Proposition 15.1** gives an upper example with Q(Γ) ≤ 11R + ∑ rᵢ. The largest possible universal coefficient in the endpoint estimate lies between 41265/4096 and 11. The main remaining loss is the upper estimate on the cost carried by the same outside faces.

These results concern a family of two-turn supports. A proof of the unrestricted orientable filling conjecture would require further arguments.

## Verification

The finite data appear in the paper. The ZIP contains the TeX and BibTeX files and two files in `anc/`. Extract it and use Python 3.10 or later with the standard library, pdfLaTeX, BibTeX, latexmk and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker reconstructs the old complex, verifies the hull tests and checks sample meshes. It derives the 55 tests, verifies the 64 pseudometrics, constructs all 34672 interpolation systems and checks their convex witnesses exactly. It recomputes the 64 matching minima by exhaustive search with prefix lower bounds. The minima sum to 82530 in units of 1/128. It also checks all 87990 pairs in Lemma 11.1 and the ordinary construction used in Proposition 15.1. No floating point optimizer is required. The proofs for general scales and sortings are in the paper. No Lean formalization is included.
