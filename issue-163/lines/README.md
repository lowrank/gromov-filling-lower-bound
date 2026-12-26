# Coupling the cap levels in the orientable filling problem

[Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Journal-style proof](lines.pdf) · [LaTeX](lines.tex) · [Exact calculations](check_lines.py) · [Archive](../lines.zip)

The [unrestricted bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains strictly above 6.224440020976. This supplement proves estimates for orientable fillings of arbitrary genus. The sharp 2π without additional hypotheses remains open.

## What the estimates say

The signed spherical projection gives 2π − area = P − T. Here P measures a possible gain from the third harmonic and T measures gradient errors and the cost of negative Jacobian. The estimates use D = P + T. Small area difference by itself does not imply small D.

- **Theorem 1.1** controls the contribution on any compact interior disk from fibers with one preimage by T plus a higher-order error in D. Negative Jacobian pays for the whole gain on the other fibers.
- **Proposition 3.2** gives an approximation by functions affine in the projected position for all higher harmonics together. Its proof uses complete lines with a Hilbert transform correction. It includes folds and critical points.
- **Theorem 4.1** shows exact equality of the integrated quadratic gain and cost for both families of affine profiles. The symmetric trace-free contribution to the cost is essential.
- **Theorem 6.1 and Figure 1** give the logarithmic integral over nested caps. Adding 12 times the cumulative comparison at height 3/5 leaves a positive coefficient for every wave except the third harmonic of the position-independent data. Its cumulative cost minus gain is strictly negative on every proper cap and zero on the full hemisphere.
- **Corollary 6.2** transfers the coupled estimate back to the surface. The positive terms are recovered up to a frequency cutoff growing as D decreases. The proof allows arbitrary higher modes in the original profiles. The remainder grows with the radius in the plane.
- **Theorem 7.1** compares the third coefficient on single fibers with the amplitude of the principal rational sheets of [Peng and Wu](https://doi.org/10.5281/zenodo.25225595). It allows arbitrary phase. The area excess estimate assumes o(ε) amplitude error and O(ε²) projected gain.

## Reproduction

The checker uses Python 3 and SymPy. It was run with Python 3.12 and SymPy 1.13.3. From this directory run

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_lines.py
~~~

The checker proves the algebraic identities using symbolic arithmetic with a free integer frequency. It verifies the derivative of each cumulative formula by computing the cost and gain separately in the meridian frame. It also checks the cofactor decomposition, the logarithmic integrals and the polynomial separation constants. Analytic estimates are proved in the PDF. There is no Lean formalization of this supplement.

Compile the paper with a TeX installation including newtx, pgfplots and embedfile. Run in a copy of this directory.

~~~sh
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build lines.tex
pdfdetach -save 1 -o build/embedded.py build/lines.pdf
cmp check_lines.py build/embedded.py
~~~
