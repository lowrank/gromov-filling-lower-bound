# Simultaneous parity bounds for square fillings of a circle

[Paper, 13 pages](simultaneous.pdf) · [Source ZIP](simultaneous-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checker](anc/check.py) · [Data](anc/certificate.json)

The unrestricted sharp filling inequality remains open. The results here address a family of integral two-turn fillings made by reversing increasing runs in a sorting of the positions. They also restrict the distribution of the distance profiles of an arbitrary Riemannian filling.

## Main results

Each selected reversal involves 8r positions and saves r² squares per turn by using a subdivided 54-square example. Write S for the sum of the savings, T = n(n−1)/2 for the conjectured minimum at perimeter 2n, and X for the resulting chain of mass 2(T−S).

* Theorem 1.1 proves an additive lower bound of 9S/8 on the mass that every odd-degree integral filling must spend outside the support of X when the selected position sets are disjoint. The sets may interleave in the original order and have different scales. The same bound holds for the support size outside X over the field of two elements.
* Theorem 1.2 allows shared positions. For k selections, let b be the largest average number of repeated positions in any nonempty subcollection, counting each occurrence beyond the first. The lower bound is at least 9S/8 − 9kb²/2. If 36kb² ≤ S, every split of X into two one-turn integral chains has average cost at least T. Corollary 1.3 treats random one-turn fillings.
* Lemma 3.2 and Proposition 5.4 address double counting. A curve carrying several odd parities must have two separated visits for each. A single length estimate accounts for all those visits. Corollary 6.3 gives an extra area cost when a level component carries several parities.
* Theorem 7.1 bounds the area distribution of boundary distance profiles for any Riemannian filling. The distances in this statement are to a prescribed set of profiles. The estimate alone does not give the sharp total area.

For the example at 189 positions in Section 8, four selections share one position and save 144 squares per turn. Splitting requires at least 152 cancelling pairs. The exact minimum for that example is unknown here.

## Verification

Unzip the source in an empty directory. With Python 3.10 or later and a TeX installation with latexmk, pdfLaTeX, BibTeX and newtx, run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

All finite inputs appear in the paper. The data file expands the signed arrays in Appendix B as integer matrices. The Python checker uses only the standard library. It checks the 54 squares and their subdivisions, parity, separation, all 32 boundary neighborhoods and the connected components of ordered quadruples. It also checks five sorting examples at 24, 48, 47, 94 and 189 positions. The arguments for arbitrary sortings, lengths, allocations and Riemannian area are mathematical proofs in the paper. No Lean formalization is included.
