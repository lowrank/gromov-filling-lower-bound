# Localizing strip area in square fillings at different scales

[Paper](mixed-scales.pdf) · [Source ZIP](mixed-scales-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checker](anc/check.py) · [Data](anc/certificate.json)

At each step of a reduced sorting, reverse a contiguous increasing run. Use the specified 54-square two-turn filling at k unit steps, each on eight positions. At h additional steps of any size at least three, allow arbitrary two-turn fillings inside their subcubes. Use a doubled ordinary square at every remaining interchange.

* Theorem 1.1 gives a lower bound of max{140k, 165k + 15 − 15h}/163 cancelling pairs in every integral split for k ≥ 1. The same bound counts faces that have a vertex outside the prescribed set after reduction modulo two. All vertices of the h additional subcubes are included in the prescribed set. The estimate has no dependence on their sizes.
* Section 6 restricts each strip area to the intervals of the unit steps and ordinary interchanges. Proposition 9.2 shows that the relevant coordinate differences on each edge still have sum at most 163/5. This extends the pure unit estimate to mixtures of scales.
* Theorem 1.2 uses all the marks when their fillings are subdivisions at scales rᵢ. The total saving per turn is R = ∑ rᵢ². The splitting cost is at least 9R/32768, including when k = 0. Proposition 12.2 gives a Lipschitz extension with constant 64 on the full set of coordinates.
* Corollary 14.1 applies the bounds to the mean of a random integral one-turn filling.

For example, if every additional step is a scale-two subdivision and k ≥ 334h with k ≥ 1, every split recovers strictly more than the total saving. In general the estimates leave a gap at larger scales. The unrestricted sharp orientable filling inequality remains open. These proofs have not been formalized in Lean.

## Reproduction

Extract the ZIP. Use Python 3.10 or newer with the standard library, pdfLaTeX, BibTeX and the newtx fonts. From the root of the archive run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The paper includes all finite inputs. The checker verifies the chain, parity systems, strip calculation, short paths, triangle and quadruple tests, separation of the geometric cells, varying group counts and rational inequalities.

As additional tests it checks the rank bounds on the 768 reduced adjacent sortings on five positions and an overlapping example, the cycle bounds for 3 through 12 positions, interval comparisons through group length 14, and subdivisions at scales 1, 2, 3, 4 and 6. The general estimates are analytic and combinatorial.
