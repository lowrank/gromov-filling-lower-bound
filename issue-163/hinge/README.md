# One-sided tests and crossing angles in the circle filling problem

[Seven-page proof](hinge.pdf) · [Source](hinge.tex) · [Symbolic checker](check_hinge.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

[Mingchang Liu's preprint on the Blaschke–Lebesgue problem](https://hexagonmath.org/2612.01390v1) uses the support functions of segments as one-sided tests of an equilibrium measure. This note applies a positive-part test to the distribution of tangent lines in the closed extremal problem associated with orientable circle fillings. It does not use or verify the conclusions of Liu's preprint.

* **Theorem 1.1** gives a quantitative deficit in a weighted count of crossings at angles below 60° for any hypothetical closed extremal configuration of area below 2π. Relative to the round law there must also be an unbounded excess at arbitrarily small angular scales. The proof uses the [extremal law and crossing formula](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) and the [exclusion of atoms and square integrable densities](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/166f684634f164a8a0659e7cf76f9cc65985c2fe/issue-163/noatoms/atomless.pdf).
* **Theorem 2.1** is a standalone sharp estimate for every isotropic probability measure on unoriented lines. In the stated one-parameter family the unique cutoff giving a strictly positive margin over every higher Fourier mode after conditioning on a crossing is 60°. The extreme coefficients occur at indices 4 and 3.
* **Theorem 4.1** computes the first-order Riemannian area cost of a continuous directional length increase required on all chords of a flat disk. The formula allows arbitrary orientable genus. Corollary 4.2 gives a sharp discrepancy for a positive-part test on a disk or square.

A lower bound of the round value on the left of (1.3), established independently for the minimizing loops, would suffice to prove the orientable circle inequality. That step is open. The [unrestricted lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**. These are analytic arguments in a research draft, with no Lean formalization.

## Checks

Use Python 3 with SymPy 1.13.3. The checker covers algebraic identities, signs and scalar comparisons. It does not prove the geometric statements or the limiting arguments.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_hinge.py
~~~

To rebuild the proof, use latexmk with the packages listed in the preamble, including newtx, TikZ and embedfile.

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build hinge.tex
pdfdetach -save 1 -o build/embedded.py build/hinge.pdf
cmp check_hinge.py build/embedded.py
~~~
