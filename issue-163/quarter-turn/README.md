# Moving four points and the cost of splitting a square filling

[Paper, 15 pages](quarter-turn.pdf) · [Source ZIP](quarter-turn-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

The conjectured minimum for an orientable bipartite square filling at perimeter 2n is T = n(n−1)/2. At perimeter 16 the minimum is 28. At perimeter 18 it lies between 35 and 36. The general circle filling inequality remains open.

## What the moving points detect

Theorem 1.1 constructs an integral two-turn chain at perimeter 16r. Half of this chain saves r² squares relative to T. Every odd-degree integral filling uses at least 9r²/8 squares outside the support, counted with multiplicity. This bound also holds over the field of two elements. It forces an average cost of at least T + r²/8 in every integral split into one-turn fillings and in every random one-turn filling whose mean is the half-chain.

Section 3 proves a length bound on level curves of the distance to a union of triangles. Four marks on the curve advance together through a quarter turn. Their labels would have to join a quadruple to its cyclic shift. Section 4 certifies that the available ordered quadruples split into eight components, each of size 231, with no such path. Section 5 proves the area estimate by subdivision and coarea. At the original scale the exact splitting cost is four cancelling pairs.

The result controls the specified family. Other low-mass chains may have very different supports. Section 7 explains what would suffice more generally.

## Finite costs

Theorem 1.3 and Section 6 give the real minima 373/14 and 1359/40 at eight and nine positions. At eight positions the integral minima for degrees 1, 2, 3, 14, 28 are 28, 54, 80, 374, 746. The first degree attaining the real ratio is 28. At every degree d at least 30 the integral minimum is the ceiling of 373d/14. At nine positions, a 35-square list satisfies every symmetric boundary test. The full integral boundary equations at that cost are unresolved.

## Reproduction

Extract the ZIP and run the following commands from its root. The checker uses Python 3.10 or newer with the standard library. The document uses pdfLaTeX, BibTeX and the newtx fonts.

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The paper contains the complete finite input in Appendices A through E and the subchain in Section 5.4. The JSON stores the same integers, with the sparse arrays of Appendix E expanded into matrices. The checker uses integer arithmetic and enumerates all oriented squares at both sizes. It checks the cochains, boundary equations, short loops, separating inequalities and components. It also constructs the refined chains at r = 1, 2, 3, 5, 8 as examples. The proof for all r is in the paper. No optimization solver is required. The mathematical argument has not been formalized in Lean.
