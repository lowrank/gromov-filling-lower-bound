# Odd eigenvalues and shortest loops in the circle filling problem

[Twelve-page paper](spectral.pdf) · [LaTeX source](spectral.tex) · [Exact checks](check_spectral.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

These results concern a strict closed minimum below 2π as in (1.1). Any failure of the orientable circle filling conjecture would supply such a minimum. Its area C can be smaller than the original filling area. Write X for the orientation double and D for the deck involution. An odd function has opposite values at x and Dx. All Dirichlet energies in the statements are divided by area, without the factor 1/2.

## Results

* **Theorem 1.1** proves that the first odd eigenvalue is strictly greater than 2 on each fixed X. The third odd eigenvalue is at least 2 + η for an absolute η > 0. The first nonconstant eigenvalue of the quotient is at least 8 − 8C/π². The argument gives no uniform improvement over 2 for the first odd eigenvalue in the original metric.
* **Proposition 4.1** uses the crossing probabilities to determine a single quadratic form on three-dimensional space from many elliptical sections. **Lemma 5.1** handles the possible zeros of maps by an odd perturbation. **Lemma 6.1** bounds the mean positive discrepancy for triples by 30√e for odd maps to the unit two-sphere of normalized energy 2 + e, with a consistent choice of signs.
* **Theorem 1.2** proves a uniform energy gap for odd maps into unit spheres of any dimension, including the unit sphere in a separable Hilbert space. **Corollary 1.3** changes the area density within fixed bounds to obtain a uniform first odd spectral estimate. That change need not preserve the shortest-loop lengths.
* **Corollary 1.4 and Section 7.1** give a common probability weight, between 5/6 and 7/6 times normalized area, for which every odd 1-Lipschitz function has mean squared sine uniformly below 1/3. This includes every antipodal distance difference divided by two. The same weight gives a uniform excess in a weighted integral of neighborhood masses for every separator. The reference is the neighborhood of a great circle on the round sphere.

The constants η and κ are existential. The open geometric step is to produce a separator or a distance test violating these constraints. The unrestricted orientable bound remains [A > 6.224440020976](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845).

## Inputs and verification

The paper uses three previous research manuscripts. The [closed extremal construction](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) supplies isotropy, regularity, smooth approximations and the odd Wirtinger inequality. [Atomless angular occupation](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/166f684634f164a8a0659e7cf76f9cc65985c2fe/issue-163/noatoms/atomless.pdf) is used in the fixed first eigenvalue argument. The [triple comparison](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/d7dc8165a50bac2ab0763b624134ca1d09dfac5d/issue-163/triangles/triangles.pdf) supplies the marked crossing identity, the metric ball bound and the uniform discrepancy for all consistent pairwise sign choices.

The geometric and analytic proofs have no Lean formalization. The accompanying SymPy checker verifies scalar calculations and a rational example with 20 plane sections, three initial planes, and four neighbors removed per vertex including itself. To run with Python 3 and SymPy 1.13.3 use

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_spectral.py
~~~

The PDF embeds a copy of the checker. To rebuild with latexmk and the packages in the preamble, including newtx and embedfile, use

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build spectral.tex
pdfdetach -save 1 -o build/embedded.py build/spectral.pdf
cmp check_spectral.py build/embedded.py
~~~
