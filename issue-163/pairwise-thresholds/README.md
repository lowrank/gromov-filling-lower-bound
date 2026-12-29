# Pairwise independent thresholds in square fillings

[Paper, 17 pages](pairwise-thresholds.pdf) · [Source ZIP](pairwise-thresholds-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

In a reduced sorting, select reversals of size 8r and use the specified subdivisions of the 54-square integral two-turn filling. The saving per turn is r² for each selected step. Write R for the sum of these savings. All scales and overlaps allowed by the sorting are included. Unselected steps may be doubled adjacent interchanges or free reversals, with every square in each free subcube allowed.

Reduce an odd filling modulo two. Let C be its outside squares, m their number and Γ their boundary. In an integral splitting, m is a lower bound on the number of cancelling pairs added. If the unselected steps are all interchanges, a split whose mean mass is at most the conjectured one-turn minimum would use at most R such pairs.

## Results

* Theorem 1.1 gives a lower bound of (8793397/2162160)R on the sum of coordinate projection areas counted with multiplicity, with only the labels on Γ fixed. An area expectation uses two thresholds at a time. A joint choice of eight thresholds preserves all these expectations while retaining a common boundary for the projected crossings.
* Corollary 1.2 excludes m ≤ R whenever some real relabelling fixing Γ has total coordinate range at most four on every outside square. If each actual outside face varies in at most four positions, then m > 4R/3.
* Theorem 1.3 strengthens the projection bound on each step with no three-bit grid edge in Γ. If this holds on every selected step and each outside face varies in at most five positions, then m ≥ R + (∑ rᵢ)/11. Equation (1.8) treats mixed cases.
* If the outside faces are ordinary cube squares, the exact minimum m equals (11R + ∑ rᵢ)/2. An integral one-turn filling attains this. When the unselected steps are all interchanges, Corollary 9.2 gives the same value for the splitting cost under the ordinary outside restriction.
* Theorem 1.4 treats a single eight-position step. For the sum T of the eight minimum cut costs, m ≥ 4, T ≥ 24 and T + 2m ≥ 36. The pairs (4,28) and (6,24) occur.

These results concern the stated family of supports. The sharp bound for unrestricted orientable circle fillings remains open. The proof has not been formalized in Lean.

## Reproduction

Use Python 3.10 or later with its standard library, pdfLaTeX, BibTeX and the newtx fonts. Run the following commands from the extracted source archive.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The paper prints the complete finite input. The checker uses integers and rational numbers. It checks the chain, hull intersections, short cycles, cones, both pairing calculations, the 170 five-position squares and the subdivisions and signed attaining examples at scales 1, 2, 3, 4 and 7. For the threshold calculation it regenerates the 932 polygons, checks the subdivision, computes the truncated price for 681 ordered tile lists and integrates the prices. The final lines report the mean lower bound 8793397/2162160 and successful completion.

The uniform arguments for arbitrary scales and real labels are in the paper. The ZIP contains a TeX file, a BibTeX file and separate Python and JSON files in the anc directory. To verify the distributed files against the checksum manifest, run the following in the release directory.

~~~sh
sha256sum --check SHA256SUMS
~~~
