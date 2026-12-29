# Strip projections and the cost of splitting square fillings

[Paper](strips.pdf) · [Source ZIP](strips-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checker](anc/check.py) · [Data](anc/certificate.json)

In a reduced sorting with k marked reversals of eight positions, insert the specified 54-square chain at each mark and a doubled cube square at each other interchange. This saves k squares per turn in the resulting two-turn filling.

* Theorem 1.1 proves that every split into two integral one-turn fillings costs at least k + 1 cancelling pairs if 1 ≤ k ≤ 10¹³. There is no restriction on the overlaps, the total number of positions or the depth of the competitor. The same lower bound holds for outside mass in every odd-degree filling.
* Theorem 1.2 removes the bound on k if the prescribed vertices have a set of centers within distance five carrying a measure with doubling constant 128 at radii at least two.
* Proposition 6.1 uses the position-dependent heights of Section 5 and the planar count of Section 4. A Lipschitz constant of 33 in the assignment of the word coordinates suffices. Section 7 proves the analytic estimate that gives the stated range.
* Section 8 gives a necessary concentration of boundary vertices in any cheaper split and explains why the doubling assumption is additional.

These results concern the specified unit blocks. General low-mass two-turn supports, subdivisions with arbitrary overlap, and the sharp orientable circle filling inequality remain open. The proof has not been formalized in Lean.

## Reproduction

Extract the ZIP. From its root, with Python 3.10 or newer, pdfLaTeX, BibTeX and the newtx fonts, run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The standard-library checker verifies the two-turn chain, a split of cost four, all 117 squares of the induced graph, the strip steps, the 457 short paths of Lemma 5.2 and the rational comparisons in Sections 7 and 8. All finite inputs are printed in the PDF. The proof for arbitrary sortings is analytic and combinatorial. The checker does not enumerate sortings or competing fillings.
