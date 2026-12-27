# A sharp comparison for squared crossing sines in the filling problem for the circle

[Eight-page proof](sine.pdf) · [LaTeX source](sine.tex) · [Exact checks](check_sine.py) · [Numerical examples](test_laws.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

Let S be the absolute sine of the angle between two independent lines in the plane drawn from the same isotropic law. We also allow a random choice of this law before both lines are drawn. Define H = 1 − (π/2) E S and B = (π/2) E S³ − 2/3.

## The comparison on directions

Theorem 1.1 proves **B ≥ (6/5) H²**. The constant is optimal. For the stronger estimate choose x between 0 and π/4 by H = 1 − x cot x. Then B is at least

~~~math
\frac{2x\cot x}{3-\tan^2 x}-\frac23 .
~~~

The value at zero is understood by continuity. Every regular grid of equally spaced lines gives equality in this stronger bound. We do not determine the sharp lower envelope between consecutive grid values. Sections 2 and 3 give the Fourier identity with two nonnegative remainders and the equality cases.

## Application to orientable fillings

In the [strict closed problem](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8083920305), write c for the closed area divided by 2π. Draw two independent shortest loops from the isotropic minimizing law. Write P for their meeting probability and K for their crossing sine, set to zero on a miss. The marked crossing formula gives H = 1 − cP and B = c E K² − 2/3 for the law of directions at a random point. Theorem 1.2 and the [uniform angular gap](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8127516249) give **E K² ≥ 2/3 + 6h²/5**. The constant h is positive and independent of genus. Its numerical value is unknown.

* Theorem 4.1 compares the true third squared sine with its prediction from two round lines crossing a base equator. The signed gap survives averaging over [complete triples](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8109500893). Corollary 4.2 uses only the three angles and gives a lower bound linear in H.
* Theorem 5.1 tests the centered matrix of squared crossing cosines on seven loops against the positive semidefinite matrices of rank at most five. A signed test needs only five loops. These tests use fixed rules for the pair entries. Equation (5.1) specifies the tolerance and probability in terms of h.
* Section 5.2 permits choices made after seeing the whole sample. This version uses only actual crossings and a larger sample size depending on h.

The missing implication is a geometric upper bound on the crossing statistic. The [unrestricted orientable lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**.

## Verification

The exact checker verifies the scalar identities, constants, meeting patterns and matrix calculations. It is embedded in the PDF. The geometric and measure arguments are in the paper and have no Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_sine.py
~~~

The optional floating point experiment uses 399 regular grids and 5,000 randomly generated isotropic laws. It was tested with NumPy 2.4.4 and SciPy 1.17.1.

~~~sh
.venv/bin/python -m pip install numpy scipy
.venv/bin/python -B test_laws.py
~~~

For a local PDF build use latexmk, the LaTeX packages in the preamble and pdfdetach from Poppler.

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build sine.tex
pdfdetach -save 1 -o build/embedded.py build/sine.pdf
cmp check_sine.py build/embedded.py
~~~
