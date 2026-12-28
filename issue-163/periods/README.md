# Harmonic periods in the Green function method for the circle filling problem

[Paper, 11 pages](periods.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](periods-source.zip) · [Checks](anc/check.py)

## Results

On the orientation double of a fixed closed nonorientable surface, one can optimize the average of the norms of Green gradients by adding smooth co-closed forms at the poles. The full optimum recovers the infimal admissible area in that conformal class.

- Theorem 1.1 removes the even harmonic part and constructs explicit examples in which removing the entire odd harmonic part raises the minimum cost. Theorem 1.2 gives a necessary condition in terms of periods of shortest arcs.
- Corollary 4.2 proves that omitting almost any prescribed pair of odd harmonic directions raises the infimum in these examples. Their areas are above 2π.
- Theorem 5.1 shows that one can always omit any one prescribed odd harmonic direction. For a generic such direction, selecting the location of the pole along arcs on which the chosen period vanishes fixes every other odd harmonic component. Equation (5.3) gives an exact formula with scalar corrections and probability densities on finitely many arcs per trial.

The remaining target is a uniform upper bound of π³ on the infimum of the unnormalized squared norm in (5.3) in the relevant odd Euler genera.

## Reproduction

Extract the source ZIP in a fresh directory. With TeX Live, latexmk, Python 3 and SymPy run

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~

The script verifies scalar calculations for the bands, the distribution of inclinations, the normalization and the period translation. The geometric and analytic arguments are in the paper. In this directory use `sha256sum -c SHA256SUMS` to check the release.
