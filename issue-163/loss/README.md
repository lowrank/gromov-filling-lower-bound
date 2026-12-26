# Local gradients and compatibility across Fourier levels

The computer-assisted lower bound for the orientable filling area of the intrinsic circle of length 2π is **6.224408145006**, strictly, in arbitrary genus. The hemisphere has area 2π. The sharp inequality remains open.

[Proof with embedded verifier](loss.pdf) · [TeX](loss.tex) · [Programs and data](supplement) · [ZIP](../loss.zip) · [Previous result](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8088317169)

## What accounts for the gap?

Freeze the entire boundary-distance profile at a point of the hemisphere. A pointwise area inequality also has to hold for other gradients at that same profile. Smooth disk fillings can approximate the trial gradients at separate points. Varying the gradients increases the integrated density by more than **97.48% of the current gap**. This compares the current form to its own pointwise supremum. It does not assert that a different form must lose the same amount.

| Fixed form | Strict lower bound | Gradient share greater than | Ceiling for changing just the scalar term |
|---|---:|---:|---:|
| Previous position certificate | 6.224313181007 | 97.3356% | 6.2250568219 |
| Reoptimized mixed functions and eight diagonal terms | 6.224401087471 | 97.4702% | 6.2250785185 |
| Also using the third-mode identity | **6.224408145006** | **97.4868%** | **6.2250814262** |

The last column allows the scalar coefficient to depend on the entire profile. All other coefficients stay fixed. These ceilings concern the method. Theorem 1.1 is the unconditional lower bound on filling area.

Section 4 locates 61.48% of the loss between heights 0.1 and 0.5 above the equator. Section 5 explains why the trial gradients cannot coexist on a filling of area at most 2π. The signed level average of the third tangential mode has a boundary constraint and a derivative controlled by the third radial mode. Matching the trial averages on Fourier radii 0.5 to 0.8 would force area above 6.30221. Theorem 5.3 also treats perturbations in the integral of the absolute difference. It concerns the specified trials. Other near-maximizers could have different averages.

## Reproduction

Use Python 3.10 or later and its standard library. Run from this folder.

~~~sh
sha256sum --check SHA256SUMS
cd supplement
python3 -B check_both.py 5
python3 -B diagnose.py
~~~

The optional worker count applies to the first command in the supplement. It rebuilds all 288 endpoint estimates from the original weights, checks the three strict lower bounds in units of 10⁻¹² and compares every cubic coefficient to the supplied controls. The second program checks the cap integrals, local gradient comparison, scalar ceilings and compatibility estimates. The computations use integer and rational arithmetic. The proof has not been formalized in Lean.

The PDF contains the same programs and inputs. In an empty folder with loss.pdf run the following commands.

~~~sh
pdfdetach -saveall loss.pdf
unzip verifier.zip
cd supplement
python3 -B check_both.py 5
python3 -B diagnose.py
~~~

Run [make_pdf.sh](make_pdf.sh) from this folder to rebuild the PDF with LaTeX, latexmk, zip and pdfdetach.

## Data and provenance

- The [previous position proof](https://github.com/lowrank/gromov-filling-lower-bound/blob/2c7ed20decf32021cd09c2413d7d13828514d644/issue-163/position/position.pdf) gives the matrix reduction. The inputs pole160.json.gz, shifts.json.gz and position.json.gz are unchanged. The original angular checks run again.
- The file tuned.json.gz holds the new knot values and eight changes of diagonal coefficients at scale 2⁵⁰. The seven integers per radial interval in flux.json.gz are cubic Bernstein coefficients on the two halves with a common midpoint, at scale 24 × 10²⁸.
- The three files old_controls.json.gz, controls.json.gz and flux_controls.json.gz store the resulting radial increments for forms 0, 1 and 2. The first program independently reconstructs them. The second uses them to shorten the calculation.
- The directions for the comparison come from the [earlier radial analysis](https://github.com/lowrank/gromov-filling-lower-bound/blob/2c7ed20decf32021cd09c2413d7d13828514d644/issue-163/gap/gap.pdf). The [disk construction](https://github.com/lowrank/gromov-filling-lower-bound/blob/2c7ed20decf32021cd09c2413d7d13828514d644/issue-163/degree_one/radius.pdf) realizes the smooth local comparisons. No bound on the areas of those auxiliary disks is used.
