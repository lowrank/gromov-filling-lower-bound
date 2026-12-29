# Crossing ranks and the cost of splitting square fillings

[Paper](crossing-ranks.pdf) · [Source ZIP](crossing-ranks-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

Start with a reduced sorting. Insert the specified two-turn chain of 54 squares at each marked reversal of eight positions and a doubled cube square at every other interchange. The resulting filling saves one square per mark per turn.

* Theorem 1.1 proves that for every k ≥ 1 the cost of splitting this filling into two integral one-turn fillings is at least (165k + 15)/163 cancelling pairs. The lower bound also applies to the outside mass of every odd-degree filling. The marks may overlap in any way permitted by a reduced sorting.
* Theorem 1.2 gives an extension into the cube with the ℓ¹ metric and Lipschitz constant 163/5 on any finite graph with compatible prescribed words. There is no size limit or doubling hypothesis.
* Sections 4–6 prove the strip area estimate. Section 7 uses the sorting order to bound the number of crossings at each rank. Section 8 assigns a length to each edge for each bit and proves that paths between opposite bits have length at least one. Section 9 combines the two arguments.

The result concerns the specified eight-position blocks at their original scale. Arbitrary subdivisions and general two-turn supports still require further arguments. The sharp orientable circle filling inequality remains open. The proof has not been formalized in Lean.

## Reproduction

Extract the ZIP and run the following commands from its root. Use Python 3.10 or newer with the standard library, pdfLaTeX, BibTeX and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker verifies the two-turn chain, a split of cost four, the induced graph, all 117 induced squares, all 457 short paths used in Lemma 5.2, the strip steps and the rational inequalities in Sections 8 and 9. The paper prints the complete finite input.

The checker also tests the two rank lemmas on all 768 adjacent reduced sortings of five positions and on a sorting with two overlapping marks on 15 positions. These examples use finite initial segments of the record lists. The general statements are proved in the paper independently of these tests.
