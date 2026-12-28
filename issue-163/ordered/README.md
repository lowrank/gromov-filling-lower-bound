# Ordered samples and the stable filling area of the circle

[Paper](ordered.pdf) · [Source ZIP](ordered-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

**Theorems 13.1 and 15.1.** The monotone scalar programs on sign words converge to the stable filling area. This is the infimum of area divided by total boundary degree for compact connected oriented Riemannian surfaces with positive unit-speed coverings of the circle of length 2π. All boundary distances must dominate the distances between the corresponding labels, including distances between different components.

- Equation (13.8) gives the word optimization directly. Deleting a uniformly chosen sign preserves the action and does not increase the cost. Proposition 14.1 recovers smooth forms on a finite grid by summing signs in blocks. The error estimate 1000 n⁻¹ᐟ⁷ is intended for convergence and is too large to be useful at small sample sizes.
- Each finite program has a strict ceiling below 2π. Section 12 proves this by changing the sampled angles on a hemisphere. The diagonal semidefinite tests also have a limit formula. Equality of their limit with the scalar limit remains open.
- Theorem 15.4 compares integer and real coefficients on the same polygonal boundary. The difference of the two triangle costs approximates the difference between ordinary and stable filling area to within 0.8235 π²/m. Clearing denominators can introduce multiple boundary turns. There is no assertion that this changes the infimum.

The separate restriction to m changes of slope per half turn costs at most 0.8235 π²/m, for odd m ≥ 3. The sharp three-switch infimum is 4π²/(3√3). The five-switch infimum lies strictly between 6.42 and 7.103. Sections 10 and 11 give upper bounds for m = 5, 7, 9, 11, 13, 15. The unrestricted 2π inequality is open.

## Reproduction

Extract the source ZIP. Use TeX Live and standard Python 3.10 or later in the directory containing main.tex.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check.py
python3 -B anc/audit.py
python3 -B anc/check_layers.py
~~~

The [integer verifier](anc/check.py) checks the [five-switch data](anc/tables.json) by elimination. An [independent check](anc/audit.py) uses complex principal minors. The [polygon verifier](anc/check_layers.py) checks the [triangular layers](anc/layers.json) with rational intervals. The analytic limit, degree and duality arguments require none of these computations.
