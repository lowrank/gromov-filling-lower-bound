# Ordered samples, integer winding and the filling area of the circle

[Paper](ordered.pdf) · [Source ZIP](ordered-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

The scalar ordered-sample programs converge to the stable area per turn. The rational filling theorem of Peng and Wu, used as an external result in Section 16, implies this limit is strictly below 2π. The ordinary problem requires a single turn. Its sharp inequality remains open.

## Where the number of turns enters

- Theorems 13.1, 15.1 and 15.4 identify the scalar limit and compare integer and real coefficients for a common polygon. Theorem 16.1 proves the strict upper bound using Peng and Wu. It also constructs smooth examples of high degree with one boundary component, close to the hemisphere in marked Gromov–Hausdorff distance.
- Theorem 17.1 detects integrality from three-dimensional projections. Subtract an integral reference filling, then project to two labels and a linear combination of labels. The resulting winding numbers must be integers. The converse uses the rectifiable slices theorem of White. Sections 17 and 18 give the area comparison, finite tests and their dual formulation.
- Theorem 18.2 gives finite lower bounds with supremum equal to the ordinary orientable infimum. Removing the winding constraints gives the stable infimum. The two-cube example in Section 18 explains why triples of individual labels are insufficient. There is no rate for convergence to the integer infimum.
- Corollary 18.4 defines D as the largest integrated distance of a normalized winding number to the integers. A bound A/d + C D ≥ 2π would settle the one-turn question. The proof supplies constants at strict levels below the ordinary infimum. It also excludes a correction of order o(D) at 2π. Corollary 18.5 compares normalized windings at consecutive degrees.
- Theorem 19.1 tests a different winding, that of a coefficient along closed level curves. Under the specified energy and neighboring-mode hypotheses a limiting logarithmic amplitude must be harmonic, with periods constrained by the degree. These hypotheses are additional to the area assumption.

The restriction to at most m changes of slope per half turn costs at most 0.8235 π²/m for odd m ≥ 3. The three-switch infimum is 4π²/(3√3). The five-switch infimum lies between 6.42 and 7.103. The analytic advances do not change the unrestricted numerical lower bound.

## Reproduction

Unpack the source ZIP in a fresh directory. With TeX Live and standard Python 3.10 or later run

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check.py
python3 -B anc/audit.py
python3 -B anc/check_layers.py
python3 -B anc/check_winding.py
~~~

The [integer verifier](anc/check.py) checks the [five-switch data](anc/tables.json) by elimination. The [independent audit](anc/audit.py) uses complex principal minors. The [polygon verifier](anc/check_layers.py) checks the [triangular layers](anc/layers.json) with rational intervals. The [winding check](anc/check_winding.py) verifies the hat kernel identity and the two-cube example. These scripts do not verify the analytic theorems or solve the finite programs of Section 18.
