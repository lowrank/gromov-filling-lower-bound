# Local parity and the cost of splitting square fillings

[Paper](local-parity.pdf) · [Source ZIP](local-parity-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checker](anc/check.py) · [Data](anc/certificate.json)

## Results

A reduced sorting reverses increasing runs of positions until the order is decreasing. Each marked reversal of 8r positions uses a subdivided two-turn filling that saves r² squares per turn. The two cuts are in the original order. At a mark they must separate the active positions into groups of 2r, 4r and 2r. The same two cuts are used for the marks being counted.

* Theorem 1.1 gives the exact minimum of four cancelling pairs per marked reversal when all marks have r = 1 and satisfy the two-cut condition. The competing one-turn fillings are unrestricted.
* Theorem 1.2 gives lower bounds with mixed scales. If every mark satisfies the condition then splitting costs at least 9/8 of the total saving, regardless of repetitions of a position. Section 7.4 quantifies the effect of perturbing the two-turn chain.
* Theorem 8.1 gives a local area inequality on Riemannian surfaces. Only two of the eight Lipschitz coordinates have a boundary winding requirement.
* Section 9 gives examples with quadratically many marked reversals. For 560 positions there are 700 marks saving 700 squares per turn, with exact splitting cost 2800 pairs.

The sharp bound for arbitrary orientable circle fillings remains open. The proofs are mathematical arguments with finite exact computations. They have not been formalized in Lean.

## Verification

Extract the ZIP and run the following commands at its root. Python 3.10 or newer requires only the standard library. The PDF build uses pdfLaTeX, BibTeX and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker enumerates 293792 squares, reduces the two systems of edge and tile equations modulo two, and tests the matching split. It verifies all separating inequalities and the eight components of 252 lists for the enlarged parity calculation. It constructs five example refinements and replays two line arrangements using rational arithmetic. The general subdivision and localization arguments are in the paper. The printed arrays in the appendices supply all the finite input for the tests. The source ZIP contains two typesetting files and the checker and its data in anc/.
