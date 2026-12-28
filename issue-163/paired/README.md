# Primal and dual edge differences in the filling area problem

[Paper, 8 pages](paired.pdf) · [Source ZIP](paired-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Exact checker](anc/check.py) · [Certificate data](anc/certificate.json)

The problem is to write the prescribed matrix in equation (1.1) as a sum of signed outer products of two edge differences on the graph of binary words. One turn uses the prescribed matrix once. Two turns use twice that matrix. All multiplicities in the main problem are integral.

## Main results

- **Theorem 1.1** proves a limit formula at every fixed number of turns. A lower bound of n² − n/2 at every size n for one turn would imply the sharp discrete filling conjecture and hence the orientable Riemannian inequality at 2π. Sections 4 and 5 pair each oriented edge with its dual and account for the parity correction after refinement.
- **Theorem 1.2** and Section 6 give the following finite results. The last column is the lower bound needed at that size in the sufficient criterion.

| n | Real minimum for one turn | Integer cost for one turn | Integer minimum for two turns | One-turn threshold |
| --- | ---: | ---: | ---: | ---: |
| 3 | 39/5 | 9 | 16 | 7.5 |
| 4 | 124/9 | 14 to 16 | 28 | 14 |
| 5 | 190/9 | 23 to 25 | 44 | 22.5 |

- **Proposition 7.1** locates a positive contribution to the deficit at simultaneous interlacing changes of the two words. **Corollary 7.2** bounds the net weighted contribution required on every refinement of a putative counterexample.

At two turns the asymptotic normalized cost is at most 49/50. With real coefficients it is at most 17/18. These are bounds for the matrix problem. The map from a surface to an integer representation has only been used in one direction. The sharp one-turn inequality remains open.

## Reproduction

Extract the ZIP to an empty directory and run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker uses Python 3 and the standard library. It constructs the graph in two ways, verifies the dual pairings and both sets of upper certificates with integer arithmetic, checks the rounding by parity and tests the interlacing count. The paper prints the tables and the rules for expanding them. The TeX build uses only the manuscript and bibliography. The general arguments are written proofs and have not been formalized in Lean.

In the release directory verify the downloaded files with

~~~sh
sha256sum --check SHA256SUMS
~~~
