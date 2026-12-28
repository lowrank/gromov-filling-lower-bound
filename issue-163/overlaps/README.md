# Overlapping patches in the discrete circle filling problem

[Paper, 10 pages](overlaps.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](overlaps-source.zip) · [Exact checker](anc/check.py) · [Face and projection data](anc/certificate.json)

The paper studies the eight exceptional squares that save one square when completed to two turns around a 14-cycle. It asks whether the same saving can be used for a single turn by combining overlapping copies.

## Results

Write S for the sum of the squared scales of the prescribed copies. Each copy costs eight times its squared scale. Theorem 1.1 gives the following excess over the one-turn target of n(n−1)/2 squares after completion by ordinary cube faces.

| Placement of the copies | Lower bound for the excess |
| --- | ---: |
| Equal scale, arbitrary intervals of consecutive positions | S/288 |
| Consecutive positions, successive distinct scales separated by a factor of at least 8192 | S/1000 |
| Seven common ordered groups, arbitrary scales and subsets within each group | S |

All three estimates allow overlap, arbitrary fixed bits outside each copy and all 28 transformations in Section 1. They count the prescribed patches with multiplicity. They apply to real ordinary completions as well as integral ones.

Lemma 3.1 controls the cost of using several winding numbers. Section 4 integrates over all translations of four planar drawings. Theorem 5.1 gives a rank bound on the number of distinct faces for any prescribed ordinary boundary. Three small determinants give an integral lower bound of 22 ordinary squares for one copy, attained by the faces listed in Appendix A.

The unrestricted orientable filling conjecture remains open. An arbitrary exceptional chain may have a different boundary or lower mass after cancellation. Section 6 states the remaining inequality.

## Checks

Extract the ZIP into an empty directory, then run

~~~sh
python3 anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

Python 3 with the standard library suffices for the finite checks. The script checks four face lists, verifies the determinant polynomials by rational interpolation, and uses exact rational integration for the translated drawings. No numerical optimizer is needed. The checker does not formalize the geometric argument. TeX Live with latexmk builds the manuscript. All data for the proofs are printed in the paper.

To verify the files in the release directory, run

~~~sh
sha256sum --check SHA256SUMS
~~~
