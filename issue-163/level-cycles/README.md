# Level cycles and the cost of splitting square fillings

[Paper, 23 pages](level-cycles.pdf) · [Source ZIP](level-cycles-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

In a reduced sorting of n positions, select reversals of size 8r and use the indicated subdivisions of the 54-square two-turn filling. Each saves r² squares per turn. Let R denote the sum of these savings. Adjacent interchanges use doubled ordinary squares. Unselected reversals of size at least three are free steps. Every square in their subcubes is allowed.

* Theorem 1.1 covers every mixture of k₁ selected reversals of size 8 and k₂ of size 16. If all other steps are interchanges, every integral split costs at least R + ⌈(4k₁ + 26k₂ + 30)/326⌉ cancelling pairs. Equation (1.3) also gives an estimate with arbitrary free steps. There is no additional overlap condition.
* Theorem 1.2 covers arbitrary scales with arbitrary free steps. The outside mass of every odd integral filling, the number of outside squares in every filling modulo two and the splitting cost are each at least ⌈7R/128⌉.
* Theorem 9.3 proves a lower bound of 14R on the sum of weighted variations. Proposition 9.4 determines the exact cost of pairing endpoints independently in the comparison distances. The value 7R is attained for every sorting if the requirement that a common set of outside squares realize the pairs is dropped.
* Proposition 11.2 exhibits a cycle for which the strip loss including the rim and Hamming terms, per nonrim edge, is (52r + 13)/6. This gives equality in Lemma 11.1 at scale two and explains the limitation of that estimate at larger scales.

The sharp bound for unrestricted orientable fillings remains open. The results here concern the stated family of two-turn supports. The proofs have not been formalized in Lean.

## Reproduction

Use Python 3.10 or later with the standard library, pdfLaTeX, BibTeX and the newtx fonts. From the extracted source archive run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The paper prints all finite input. The checker uses integers and rational numbers to check the list of squares, convex hull contacts, the level cycles, the metric inequalities at the corners, all 128 signed label assignments up to complementation, the two graphs of sides and their cochains, the short excursions and the extension estimates. The enumeration of scale-two paths takes most of the time.

Additional checks include the explicit obstruction at five scales, all 768 adjacent sortings on five positions and a pair of overlapping reversals. The general proofs use interpolation, the identities on level cycles, a planar graph count and the extension argument in the paper.
