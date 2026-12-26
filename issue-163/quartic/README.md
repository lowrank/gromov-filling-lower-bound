# Sharp quartic stability for orientable circle fillings near the hemisphere

[Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Paper and figure](quartic.pdf) · [TeX](quartic.tex) · [Symbolic checks](check_quartic.py) · [Archive](../quartic.zip)

The paper concerns orientable isometric fillings of the intrinsic circle of length 2π, in any genus. The estimates require proximity to spherical profiles in measure. The [unrestricted lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains strictly above 6.224440020976.

## Results

**Theorem 1.1.** At a point x take the canonical profile, half the difference of the distances to antipodal boundary labels. Let ρ be its minimum uniform distance to a spherical profile and let d₁ be the minimum angular mean absolute distance. There are absolute positive constants δ and c such that if the area where ρ exceeds δ is less than δ², the area excess over 2π is at least c times the integral of d₁ to the fourth power. The radius and constants are existential. The result also applies to the broader family of profiles specified on page 1.

**Theorem 1.2.** There are smooth disks whose marked equator bends by order t, whose profile error is of order t on a fixed disk, and whose area excess is of order t⁴. The leading radial correction has zero integral and a tail decaying as the inverse square of the rescaled height. The earlier [cubic result](../full_hemisphere/cubic.pdf) required support in a strip of width O(t). Figure 1 explains the different scaling.

**Corollary 8.1.** The area excess controls the fourth power of the third coefficient measured on the projected unit disk over single fibers. This resolves the optimal exponent for the observable singled out by the [coupled level comparison](../lines/lines.pdf) in the stated neighborhood. It does not establish a global sign for the area excess.

## Proof and verification

Sections 2–6 use the estimates for the projection of the double from [Local filling minimality of the round hemisphere in arbitrary genus](../full_hemisphere/hemisphere.pdf). The new steps include a quantitative estimate for the inverse great-circle transform, a gradient estimate on a strip, and an estimate of the distribution of the projected boundary displacement. Section 7 constructs the examples. Section 8 uses the [equatorial projection](../transform/gauge.pdf).

Use Python 3 with SymPy. The checker was tested with Python 3.12 and SymPy 1.13.3.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_quartic.py
~~~

The code verifies scalar algebra, including the moment recurrence for the inverse transform, the radial integrals and the exact seam calibration. It also checks the exponent arithmetic. The geometric and analytic arguments are in the paper. There is no Lean formalization of this supplement.

To build in a copy of this directory with a TeX installation including newtx, pgfplots and embedfile, run

~~~sh
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build quartic.tex
pdfdetach -save 1 -o build/embedded.py build/quartic.pdf
cmp check_quartic.py build/embedded.py
~~~
