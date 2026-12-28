# First and last occurrences in square fillings of a circle

[Paper](occurrences.pdf) · [Source ZIP](occurrences-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

## The result

A reduced sorting reverses increasing runs until the original increasing list is in decreasing order. On each of k marked reversals of eight positions use the listed 54-square two-turn filling. On each remaining adjacent interchange use two copies of an ordinary square. The resulting chain saves k squares per turn.

At mark i count the first and last marked uses of each position. A unique use contributes twice. Write aᵢ for this count and u for the number of distinct marked positions.

* Theorem 1.1 gives a lower bound of one half the sum of min(aᵢ, 8) on the number of cancelling pairs needed in an integral split. The same bound applies to the number of squares outside the support in any odd-degree filling. It is at least u/2, so u ≥ 2k suffices to recover the saving.
* Corollary 1.2 gives the exact cost 4k whenever every mark has at least eight first or last occurrences. This includes every sorting in which a position belongs to at most two marks. No common cuts are required.
* Theorem 6.2 adds a projection estimate with a second cut chosen separately at each height. Section 7 includes 7000 marks on 5600 positions, with at least 14000 cancelling pairs required.

The result concerns the specified eight-position chains. Larger subdivided blocks and general low-mass supports require separate arguments. The unrestricted sharp filling inequality remains open. The proof has not been formalized in Lean.

## Reproduction

Extract the source ZIP and run the following commands from its root. Python 3.10 or newer requires only the standard library. The paper uses pdfLaTeX, BibTeX and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker reads the same input as Section 2 and the appendix. It verifies the splitting witness, all 117 squares in the induced graph, both shortest odd walk lengths, the short paths and common-neighbor exclusions, and the 50 core tile tests. It constructs the rational line arrangement for one group in the dense example and checks the height choices in all ten translated groups. The incidence proof for arbitrary sortings is in Sections 3 to 5.
