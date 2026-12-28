# One turn and two turns in the discrete filling problem for the circle

[Paper, 11 pages](words.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](words-source.zip) · [Integer checker](anc/check.py) · [Certificate data](anc/certificate.json)

## Results

For a bipartite square filling of a cycle of length 2n, count squares and measure distances on the edge graph. All surfaces are orientable. A single turn means an isometric boundary cycle. In higher degree, the length of a path between boundary vertices must be at least the distance between their labels on the original cycle.

- Proposition 2.2 gives an exact finite minimum over integral square chains on binary words, independent of genus.
- Theorem 1.1 gives the first separation of the integral and real minima. At n = 7 one turn costs 21 squares. A disk of 41 squares realizes two turns, and the real minimum per turn is 41/2. At n from 2 through 6 the two minima agree. Proposition 4.2 shows that the two-turn saving persists under refinement.
- Theorem 1.2 gives the exact cost of an ordinary cube completion for the eight exceptional faces of the disk. The cost including the prescribed patch exceeds the one-turn target by 9 squares and falls below the two-turn target by 1 square. Refinement by r multiplies both differences by r squared. Lemma 5.1 treats arbitrary block sizes and arbitrary prescribed cube circuits.
- Section 6 gives a bound for several patches and the open inequality (6.4) for all integral chains.
- Proposition 7.1 realizes the disk by a continuous piecewise reversible Finsler metric of Holmes–Thompson area per turn equal to 2π times 48/49. Both the degree and the choice of metric matter. The general orientable Riemannian 2π inequality remains open.

## Reproduction

Extract the ZIP into an empty directory. With Python 3 and TeX Live including latexmk, run

~~~sh
python3 anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The checker uses standard-library integer arithmetic. It enumerates the word graphs and all simple four-cycles through n = 7, verifies the cochain values in Section 3, reconstructs the disk from its oriented faces, and checks every pair of boundary vertices. It checks the eight-face circuit, the projection winding, all 672 ordinary cube faces for both Appendix A cochains, and the two additional completions. It needs no optimizer. The analytic extension, gluing, projection and metric arguments are in the paper. The checks are finite certificate checks and do not constitute a Lean formalization.

In this directory the release files can be checked with

~~~sh
sha256sum --check SHA256SUMS
~~~
