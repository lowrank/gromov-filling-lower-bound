# Coordinate areas and the cost of splitting square fillings

[Paper](coordinate-areas.pdf) · [Source ZIP](coordinate-areas-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checker](anc/check.py) · [Data](anc/certificate.json)

In a reduced sorting, replace marked reversals on 8r positions by the specified subdivided two-turn filling and each remaining adjacent interchange by a doubled cube square. Each mark saves r² squares per turn. Splitting the resulting chain into two integral one-turn fillings may require adding pairs of opposite squares.

* Theorem 1.1 proves that the cost of splitting is at least a universal positive fraction of the sum of the savings. This holds for arbitrary overlaps and unequal scales. The lower bound is 9/(8L²) times that sum, where L is the least Lipschitz constant of an extension of the prescribed word coordinates into ℓ¹. Section 5 bounds L uniformly using the planar graph theorem of Lee and Naor. The resulting constant is large.
* Theorem 1.2 concerns unit blocks. Among the faces of an odd filling reduced modulo two, count the ones with a vertex outside the prescribed set. If all vertices are within two units in the height metric, that count is at least 4k/3 for k blocks. The theorem and Corollary 8.3 quantify the obstruction farther away.
* Proposition 7.2 combines the unit and subdivided estimates. Proposition 9.1 expresses the extension constant by minimum cuts with common edge capacities. For one eight-position block the exact value is 7/2. A uniform upper bound of √28 would recover the entire saving for all unit blocks.

The results concern this class of two-turn supports. The sharp bound for unrestricted orientable fillings remains open. The proofs have not been formalized in Lean.

## Reproduction

Extract the ZIP. From its root, with Python 3.10 or newer, pdfLaTeX, BibTeX and the newtx fonts, run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The standard-library checker uses integer arithmetic. It verifies the input chain, induced graph, label parities, triangle and four-point separation data, all short paths and cycles in the loss calculation, the 6482 lists in Lemma 8.2, the seven binary column types and the sharp single-block extension constant. It builds the subdivisions for scales 1, 2, 3, 4 and 6 as independent tests of the construction. The proofs for arbitrary scales and sortings, including the extension, coarea and minimax arguments, are in the paper.

The PDF contains the complete finite input. The Python and JSON files are separate in the source archive.
