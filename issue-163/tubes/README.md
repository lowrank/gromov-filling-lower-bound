# Random zero sets and a quantitative gap for antipodal distance profiles

[Ten-page proof](tubes.pdf) · [LaTeX source](tubes.tex) · [Exact checks](check_tubes.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

Suppose the orientable filling inequality fails for the intrinsic circle of length 2π. There is then a strict closed minimum below 2π as in (1.1). Write C for its area, δ = 2π/C − 1, X for its orientation double and μ for normalized area on X. The closed minimum can have smaller area than the filling. An odd function changes sign under the deck involution.

## Results

* **Theorem 1.1** bounds the mean of sin² h under μ by 1/3 − δ^(5/2)/9 for every odd 1-Lipschitz h. This includes all half differences of distances to an antipodal pair. On a round sphere the moment for each of these functions is exactly 1/3.
* **Corollary 1.2 and Lemma 4.2** apply to every closed separator with sides exchanged by the deck involution. At a specified radius asymptotic to √δ/2 the normalized area of its closed neighborhood exceeds the round equatorial value by at least 33 δ^(3/2)/80. There is also an integrated excess over all radii.
* **Theorem 1.3** shows that the exponent 5/2 is optimal when the band and spectral inequalities (1.6) and (1.7) are used only as conditions on one probability distribution. Section 5 gives the density and verifies all radii and all spectral tests. Its realization on a surface is unknown.
* **Theorem 1.4** controls mixtures of profiles at the same point. A single probability weight with density between 5/6 and 7/6 relative to μ gives a gap of at least δ/144 below 1/3 for all profiles. For δ at most 1/100 the gap is at least δ/36. Equation (6.2) gives the dependence on a free parameter. Lemma 6.1 gives a mean squared differential bound for any smooth odd unit vector map using random hyperplanes.

The argument supplies necessary conditions for a counterexample. The [unrestricted orientable lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains A > 6.224440020976. Constructing a separator or mixture violating these estimates would give a way to rule out the closed minimum.

## Inputs and checks

The [closed extremal construction](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) gives smooth admissible approximations, the limiting metric and the odd Poincaré inequality. The [crossing identity](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/d7dc8165a50bac2ab0763b624134ca1d09dfac5d/issue-163/triangles/triangles.pdf) bounds the possible range of δ. The [previous spectral paper](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/e51f1ecddfe5eca0ffb14cfd5feeae945ca1068b/issue-163/spectral/spectral.pdf) gives a complementary uniform but existential gap for a changed weight.

The Python checker verifies scalar identities, rational bounds, the example's moment and the constants for mixtures. The analytic and geometric proofs have no Lean formalization. Use Python 3 and SymPy 1.13.3.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_tubes.py
~~~

The PDF embeds a copy of the checker. To rebuild with latexmk and the packages in the preamble, including newtx, TikZ and embedfile, use

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build tubes.tex
pdfdetach -save 1 -o build/embedded.py build/tubes.pdf
cmp check_tubes.py build/embedded.py
~~~
