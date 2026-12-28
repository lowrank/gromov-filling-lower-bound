# Incident edge differences and integral square fillings

[Paper, 12 pages](incident.pdf) · [Source ZIP](incident-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Exact checker](anc/check.py) · [Data](anc/certificate.json)

The sharp orientable circle filling inequality remains open. This paper gives two exact formulations of the discrete problem. The norm is the sum of the absolute values of all matrix entries. Both formulations use integer coefficients on pairs of incident edges of a bipartite graph.

## One turn and two turns

Let Z(d) be the least number of oriented squares with signed edge sum d times the boundary. Write M for the incidence matrix and S for the boundary matrix of Section 1.

- **Theorem 1.1** gives an exact minimum of 2Z(d) + dn for the target dS at perimeter 2n. One can allow arbitrary pairs for the positive coefficients when the negative coefficients are supported on incident edges.
- **Theorem 6.1** uses the single target R = S − Sᵀ. The minimum norm of U satisfying MUMᵀ = R is 2Z(2). Requiring U to be skew-symmetric changes the minimum to 4Z(1). It suffices to impose symmetry modulo two. The respective values on seven coordinates are 82 and 84.
- **Proposition 6.2** shows why a strict gap prevents rounding. Pair all matching sides of the triangles with odd coefficients. Every such pairing has a nonorientable component.

## Allowing disjoint pairs

When the two edges are opposite sides of a closed walk of length four, a negative term on disjoint edges can be charged two extra units. This restores the exact minimum for dS. Theorem 1.3 computes the least universal extra charges at sizes 3 through 6 as 1, 1, 4/3 and 2. Theorem 5.1 gives a criterion with a fixed boundary choice. Theorem 1.4 uses it to repeat a three-turn example with a quadratic saving at every extra charge below two.

## Reproduction

Extract the ZIP into an empty directory and run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker uses only Python 3 and its standard library. It checks the finite inequalities, reconstructs square chains, tests both matrix constructions and runs the repeated block construction on four sizes. The orientation check uses a single gluing. The assertion for all gluings and the general results are proved in the paper. No Lean formalization is included. The TeX build uses only the manuscript and bibliography. All certificate tables are printed in the appendix.

To check the files in the release directory, run

~~~sh
sha256sum --check SHA256SUMS
~~~
