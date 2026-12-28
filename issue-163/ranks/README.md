# Rank and bounded-range tests for circle fillings

[Paper, 11 pages](ranks.pdf) · [TeX](main.tex) · [BibTeX](references.bib) · [Source ZIP](ranks-source.zip) · [Exact checker](anc/check.py) · [Face data](anc/certificate.json)

The paper concerns the proposed minimum of n(n−1)/2 squares for one turn around a cycle of length 2n. The unrestricted orientable filling inequality remains open.

## Results

* **Theorem 8.1** constructs one matrix indexed by all pairs of positions. It is a sum on oriented edges, so it depends only on the ordinary edge boundary. Each ordinary square contributes rank at most one. If a chain with m exceptional squares beats the target, the matrix in Theorem 8.1 must have an eigenspace for eigenvalue one of dimension at least m+1 for every allowed inner product with invertible boundary matrix.
* **Theorem 9.2** applies the construction to the eight-square circuit in equation (1.1), allowing arbitrary scales, different ordered groups, and arbitrary gaps and exterior bits. For each patch count the pairs of positions lying in distinct groups of that patch. If each pair is counted by at most two patches, the cost of the prescribed patches and any integral ordinary completion exceeds the target by at least twice the sum of squared scales. The patches are charged with multiplicity. Equation (9.1) is valid without the limit of two.
* **Theorem 1.1** proves a uniform relative loss for all weighted sums of symmetric subadditive tests with a fixed bound K on the number of distinct positive values per test. Arbitrarily many summands and additional real linear tests are allowed. The proof covers parity tests and ranks of bounded size. It gives no practical numerical value for the loss. The tests of Section 8 grow with the perimeter and are used on the ordinary completion.

## Reproduction

Unpack the source ZIP and run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker needs only the Python 3 standard library. It checks the eight exceptional squares, all 127 signed fillings in Lemma 4.1, the principal blocks, the two determinants in equation (8.4), the rank bound modulo 101 on 672 ordinary squares and the thirteen ordinary replacement squares. The two determinant residues are 51 and 99. The proof uses the elementary bound 588 in Lemma 4.1. The explicit construction in the checker uses at most 16 negative squares.

The general arguments are written proofs. The finite calculations do not constitute a Lean formalization. The PDF compiles from the TeX and bibliography alone. In the full release directory the checksums can be verified with

~~~sh
sha256sum --check SHA256SUMS
~~~
