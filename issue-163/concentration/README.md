# A uniform angular gap in the filling problem for the circle

[Twelve-page proof](concentration.pdf) · [LaTeX source](concentration.tex) · [Exact scalar checks](check_concentration.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

A counterexample to the orientable filling inequality for a circle of length 2π would give a [strict closed minimum](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8083920305) of odd Euler genus. The closed area C may be smaller than the area of the filling. Let P be the probability that two independent shortest one-sided loops sampled from an isotropic minimizing law meet. The angular discrepancy H = 1 − CP/(2π) is a weighted sum of the mean squares of the angular Fourier coefficients of this law.

## Main results

* **Theorem 1.1** gives an absolute lower bound H ≥ h > 0, independent of genus and of the area deficit. The first nonzero projective Fourier index is at most (1 + 1/h)/2. If C ≥ 2π(1 − h/2), the probability of two sampled loops being disjoint is at least h/2.
* **Theorem 1.2** detects a signed discrepancy using finitely many moments. For a positive fraction of centers, one fixed weighted even moment of the directional derivative of a distance profile exceeds the uniform-angle prediction by an absolute amount. The pair of indices may vary between configurations. Its order has a universal upper bound.
* **Theorem 1.3** concerns paths of length π on the orientation double. If their average occupation in position and direction is uniform, a fixed fraction of the paths end a definite distance from the deck image of their starting point. This also holds on sufficiently late smooth approximations. Corollary 5.2 uses the [packing identity](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8085198734) in reference [R] to bound below the fraction of directions on which the absolutely continuous density of the shortest-loop law vanishes.

## Reading the proof

Section 2 proves a family of inequalities on an antiperiodic circle. Every sinusoid gives equality at all orders. A rational generating function sums the inequalities. In Section 3 the linear remainder cancels the unknown gradient norm after angular averaging. The [collar inequality](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8125396683) then leaves a positive term alongside a kernel concentrating at the chosen center.

Section 4 proves that a finite set of scales suffices to recover arbitrarily close to the round kernel mass at some center, uniformly in the topology. An odd map to the sphere detects a nonzero integral current in a compact limit. Weighted distance coordinates recover the sharp lower density π for the weak limit of the actual areas. Section 5 chooses the scale before truncating the angular series, and proves the crossing and path consequences.

The constants are existential. The [previous spectral result](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8126522920) applies under a separate smallness condition on H. The relative sizes of the two thresholds are unknown. The argument here leaves open configurations with nonzero low angular moments and a positive probability of disjoint loops. The [unrestricted orientable bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**.

## Verification

The checker verifies scalar identities and constants, including the circle integrand, the angular series recurrence, the linear cancellation, the determinant variation, the radial integrals and the path estimate. The analytic and geometric arguments are in the paper. They have no Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_concentration.py
~~~

For a local PDF build use latexmk, the LaTeX packages in the preamble and pdfdetach from Poppler. Compare the embedded script with the separate file.

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build concentration.tex
pdfdetach -save 1 -o build/embedded.py build/concentration.pdf
cmp check_concentration.py build/embedded.py
~~~
