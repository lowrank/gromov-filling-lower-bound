# Extending vertex labels and splitting square fillings at three scales

[Paper, 16 pages](three-scales.pdf) · [Source ZIP](three-scales-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

Start with a reduced sorting. Use the specified two-turn chain on runs of 8, 16 and 24 positions, and doubled ordinary squares at all remaining adjacent interchanges. Let k₁, k₂, k₃ be the numbers of selected steps at the three sizes. The total saving per turn is R = k₁ + 4k₂ + 9k₃. The sets of positions may overlap as allowed by the sorting.

## Results

* **Theorem 1.1** gives 64m ≥ 66k₁ + 266k₂ + 594k₃ + 6 = 66R + 2k₂ + 6, where m counts squares with at least one vertex outside the prescribed set in a filling modulo two of the circle. The estimate holds for the corresponding mass in any odd integral filling. The mean mass of the two parts in every integral split exceeds the conjectured one-turn minimum by at least ⌈(R + k₂ + 3)/32⌉. The competing squares may change arbitrarily many bits.
* **Theorem 1.2** extends compatible prescribed labels on a graph to the real cube with sum-norm cost at most 32 on each edge and at most six if an endpoint is prescribed. Each vertex at distance one may use any nearest prescribed word. The proof controls the distance of a preliminary map to every nearest word and then interpolates as a function of depth.
* **Section 13** explains the limit of the proof. At size 32 an explicit excursion requires a coefficient of at least 221/6 in the local comparison, exceeding the allowance of 29. This leaves that case open under arbitrary overlaps.

The result treats the specified family of integral two-turn chains. The unrestricted orientable filling area bound is unchanged. No Lean formalization is included.

## Verification

The finite data appear in the paper. The ZIP contains the TeX and BibTeX files and two files in `anc/`. Extract it and use Python 3.10 or later with the standard library, pdfLaTeX, BibTeX, latexmk and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker constructs the three induced graphs and solves their parity equations. It checks the short closed walks, the 56,637 short paths requiring the longer closing arc at size 24, the omitted rank weights, all 44 transitions between successive depths and all 44 comparisons within a depth. It also reconstructs the size-32 example. All these calculations use integers and rational arithmetic. The arguments for arbitrary sortings, paths and fillings are in the paper.
