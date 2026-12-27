# A spectral alternative for the filling problem of the circle

[Thirteen-page proof](dichotomy.pdf) · [LaTeX source](dichotomy.tex) · [Exact scalar checks](check_dichotomy.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The boundary circle has circumference 2π. A failure of the orientable filling inequality would give a [strict closed minimum](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8083920305) with odd Euler genus. Every orientation-reversing loop has length at least π. All statements in this paper concern these minima. The closed area C can be smaller than the original filling area.

## Main results

* **Theorem 1.1** separates the first odd and first nonconstant even eigenvalues on the orientation double from the round pair (2, 6). At each minimum either the odd eigenvalue is at least 2 + η or the even eigenvalue is at most 6 − η for one absolute η > 0. Any odd function of unit mean square and energy close enough to 2 has fourth moment uniformly greater than 9/5.
* **Theorem 1.2** allows a spatially varying error. For odd functions with mean square close to 1/3, the positive part of the squared value plus squared differential norm minus one has uniformly positive integral. This strengthens the [Lipschitz test](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8125396683).
* **Theorem 1.3** bounds the even eigenvalue below by 6 minus an explicit multiple of the square root of H, where H = 1 − CP/(2π) and P is the probability that two independent sampled shortest loops meet. For a first nonzero angular index k ≥ 3 there is a separate bound with error of order 1/k². Thus small H or sufficiently large k forces a uniform first odd gap with the original area measure.
* **Theorem 5.1** gives a five-point test involving only distances on the quotient. Four points have fixed spacings on one shortest loop. The fifth is sampled by normalized area. After truncation at π/2 and application of sine, the distances violate a squared distance inequality for Hilbert spaces by a uniform amount with uniformly positive probability.

## Reading the proof

Section 2 allows a small conformal enlargement of the metric, constructs an almost shortest equator, and uses the signed area comparison to recover two more odd coordinates. The transfer to the original metric uses conformal invariance of Dirichlet energy in dimension two and the [earlier vector estimate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8123389601).

Section 3 deforms the metric by an odd function. Every lifted orientation-reversing loop gives a path between antipodes on a round sphere, which verifies the length constraint for the deformed metric. An exact remainder in the area inequality controls the limiting fourth moment of the gradient. Squaring the odd function gives the even test. Proposition 3.3 quantifies the two spectral losses in terms of the constant in Theorem 1.2.

Section 4 relates loop averaging to the angular Fourier series of the crossing count. Section 5 shows how an approximate identity at four marked positions would constrain the signed distance kernel to rank at most three in a limit.

The uniform gap constants are existential. The argument gives no general upper bound close to 2 for the first odd eigenvalue and does not eliminate the case in which the first even eigenvalue is small. The [unrestricted orientable lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**.

## Verification

The checker verifies scalar identities and constants, including the conformal area cost, the graph determinant and round equality, the exact second-order remainder, Fourier weights, the block sum and the five-point coefficients. The analytic, geometric and probabilistic arguments are in the paper. They have no Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_dichotomy.py
~~~

For a local PDF build use latexmk, the LaTeX packages in the preamble, and pdfdetach from Poppler to compare the embedded script with the separate file.

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build dichotomy.tex
pdfdetach -save 1 -o build/embedded.py build/dichotomy.pdf
cmp check_dichotomy.py build/embedded.py
~~~
