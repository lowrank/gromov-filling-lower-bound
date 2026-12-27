# Cut systems and the filling area of the circle

[Journal-style proof and figure](barrier.pdf) · [LaTeX](barrier.tex) · [Finite checks](check_barrier.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

This manuscript gives sharp comparisons for classes of orientable isometric fillings of the intrinsic circle of length 2π, of arbitrary genus. The [unrestricted numerical bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**. All the new thresholds are existential.

## Results

**Theorem 1.1.** Suppose the handles are contained in disjoint interior subsurfaces with one boundary circle each and the complement is connected of genus zero. Measure each boundary diameter in the original surface. For every fixed bound on the sum of the squared diameters, a sufficiently small largest diameter implies area at least 2π. Equality determines the round hemisphere. The number and genera of the subsurfaces are unrestricted. For example, diameters at most L/√m for m subsurfaces suffice for all sufficiently large m with L fixed.

**Theorem 1.2.** If disjoint cuts leave a connected surface of genus zero, a sufficiently small sum of squared cut lengths gives the same sharp comparison. There is no distance condition between the cuts and the marked boundary. The full statement uses length times diameter, includes both copies of each retained cut and allows the two kinds of reduction together. Corollaries 4.3 and 5.3 give conformal versions using disjoint annuli.

**Theorem 1.3.** In the larger closed extremal problem, a strict minimum below 2π and all smaller odd Euler genera must place a universal positive fraction of the isotropic law on shortest one-sided loops with nonorientable complement.

## Proof and dependencies

- Sections 2–4 pass the area to a disk by degree, uniformize the planar remainder with circular holes and recover the profiles from a limiting equality in Pu's inequality.
- Section 5 compares two choices of boundary extensions by varying one on part of the label circle, with the rest of the labels fixed. This permits a return to the original metric after closing nonseparating cuts.
- Sections 6–7 apply the same area transfer on the orientation double. Separation by characteristic loops gives compactness.
- The closing arguments rely on the earlier [local comparison](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/dbbb07a24467dce639047e3c229ec5e4865ffc2d/issue-163/full_hemisphere/hemisphere.pdf) and [fourth-power stability theorem](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/dbbb07a24467dce639047e3c229ec5e4865ffc2d/issue-163/quartic/quartic.pdf). The third theorem additionally uses the [closed extremal construction](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/dbbb07a24467dce639047e3c229ec5e4865ffc2d/issue-163/extremal/extremal.pdf) and [fixed circle crossing estimates](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/dbbb07a24467dce639047e3c229ec5e4865ffc2d/issue-163/position/cutting.pdf).

## Verification

Use Python 3.9 or newer with the standard library. Rebuilding the PDF also requires latexmk and the LaTeX packages in the preamble, including newtx, tikz and embedfile.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_barrier.py
latexmk -pdf -halt-on-error -outdir=build barrier.tex
pdfdetach -save 1 -o build/check_embedded.py barrier.pdf
cmp check_barrier.py build/check_embedded.py
~~~

The script checks the weighted determinant expansion at eight sizes through 64, the derivative in the ellipse maximization, the four label cutoffs, the cylinder costs, and scalar bounds for the annulus and crossing arguments. The manuscript and its cited research drafts are analytic proofs awaiting independent review. There is no Lean formalization or computed value of the neighborhood thresholds.
