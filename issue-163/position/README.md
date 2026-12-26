# The third Fourier coefficient in the filling area inequality

For the intrinsic circle of length 2π, the infimum of the areas of compact connected orientable Riemannian isometric fillings is **strictly greater than 6.224313181007**, uniformly in the genus. The remaining gap to the hemisphere is about 0.05887. The proof is computer-assisted and has not been formalized in Lean.

[Main proof](position.pdf) · [TeX](position.tex) · [Verifier](supplement/check_position.py) · [All papers, sources and data](../position.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## What changed

The [coupled pole argument](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8082201103) retains the differentials of the higher Fourier modes. We also keep the value of the third coefficient relative to the phase of the first. It lies in an explicit disk. Proposition 3.2 explains a constraint across radii. The signed area traced by the third coefficient below a level is given by a flux through the level, and the disk bounds this flux.

The position-dependent terms in (3.3) vanish on the boundary. Their differentials change the pointwise cost, allowing a larger boundary integral after the other terms are adjusted. Section 5 reduces the position test to a real matrix of order six. A rational polygon contains the entire disk. The proof uses positivity before Schur complementation to pass from the vertices to the disk. Radial interpolation uses a common set of moments at the two ends and cubic Bernstein coefficients on the two half intervals.

| With 160 positive odd modes, the infinite pole sum and 144 intervals | Strict lower bound |
|---|---:|
| Separate endpoint estimates | 6.223868378379 |
| Previous two-coordinate coupling | 6.224080170559 |
| New order of elimination with all additional primitives zero | 6.224072670422 |
| New order of elimination with the additional primitives | **6.224313181007** |

The net increase over the previous result is 0.000233010448. The original angular weights and both compressed input files are unchanged. The new input [position.json.gz](supplement/position.json.gz) contains just the knot values and two integers specifying the dimensions. Every scalar correction used in the theorem is reconstructed by the verifier. The earlier [finite position obstruction](https://github.com/lowrank/gromov-filling-lower-bound/blob/437b71348531428c4d8598577fe18ad432087fcd/issue-163/gap/gap.pdf) still gives a strict theoretical deficit for tests with only the first and third position frequencies. Refining those tests alone cannot yield 2π.

## Reproduction

Use Python 3.10 or later with the standard library. From this directory run

~~~sh
sha256sum --check SHA256SUMS
cd supplement
python3 -B check_position.py 5
~~~

The optional argument is the number of parallel workers. The verifier reconstructs all 288 endpoint estimates, checking the reciprocal-weight constraints and 322 pivots at each endpoint, and then the cubic and position estimates. It uses integers and rational numbers. Allow several minutes. The last lines should read

~~~text
Original endpoint bound in units of 10^-12 6223868378379
Without the new primitives in units of 10^-12 6224072670422
Added action excluding pole, scaled by 10^18 -384318255651746
Added pole coefficient, scaled by 10^18 346912912938535
New bound in units of 10^-12 6224313181007
verified
~~~

The main PDF also embeds all seven required files. In an empty directory containing only that PDF, run

~~~sh
pdfdetach -saveall position.pdf
python3 -B check_position.py 5
~~~

The archive has an additional diagnostic. Run `python3 -B check_signs.py` from the supplement directory to compare a direct product-rule calculation against the matrix lift with a sample of integer covectors at each endpoint where the new terms occur. This sample check plays no role in the proof. The previous two-coordinate result can be reproduced separately with `python3 -B check_joint.py pole160.json.gz shifts.json.gz 5`. To build any paper from this directory use `latexmk -pdf position.tex` or substitute the appropriate source name.

## Companion papers on the closed extremal problem

These are separate analytic manuscripts. They give restrictions on a hypothetical counterexample in the [closed extremal construction](https://github.com/lowrank/gromov-filling-lower-bound/blob/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf). The enlarged closed problem has minimum C, which could be less than the filling area. The bound 6.224313181007 concerns the original orientable fillings. The main proof above uses none of these manuscripts.

| Paper | Conclusion and scope |
|---|---|
| [Fixed circles and noncharacteristic loops](cutting.pdf) · [TeX](cutting.tex) | A fixed minimizing segment on the double has a quantitative crossing probability. Applying this to short circles shows that positive mass must lie on one-sided loops with nonorientable complement. In the least failing odd genus this mass exceeds 10% if C ≤ 6.231422973. |
| [Angular gaps for C¹,¹ metrics](gapflow.pdf) · [TeX](gapflow.tex) | For a positive C¹,¹ metric, uniform spatial occupation by equal-period one-sided closed geodesics forces uniform angular occupation after symmetrization. This removes the earlier condition on the exceptional set for second derivatives. |
| [Integral curvature bounds](bounded.pdf) · [TeX](bounded.tex) | The return argument also works under a uniform integral curvature hypothesis on smooth approximations. It covers a distributional Laplacian of the log length factor bounded by a constant plus finitely many inverse powers of distance with exponent less than one. General extremal metrics have no such established regularity. |
| [Angular transforms attain every disk value](branching.pdf) · [TeX](branching.tex) | For any prescribed nonzero disk value the angular Schur function has an odd-multiplicity preimage on a positive-area set of fibers. The set may depend on the value. The proof rules out a common finite Blaschke factor with a regular inverse branch at zero. |

The sharp bound of 2π remains open.
