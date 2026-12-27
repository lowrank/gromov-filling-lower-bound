# A uniform discrepancy for triples of shortest loops

[Ten-page paper](triangles.pdf) · [LaTeX source](triangles.tex) · [Exact checks](check_triangles.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

Fix a shortest one-sided loop and record where and at what angles two others cross it. Put the first loop on a round equator and draw the great circles with the two given inclinations. Their angle predicts a value for the sine of the third crossing. The prediction is exact on the unit round projective plane.

## Results

* **Theorem 1.1** concerns the isotropic loop laws at the strict closed minima described in (1.1). In any such configuration a positive fraction of independent triples must meet pairwise and have a true sine exceeding the prediction by a fixed positive amount. One can require all three sines and all three separations along the loops to be bounded away from zero. The thresholds are independent of the genus and of how close the closed area is to 2π. Their values are existential.
* **Proposition 3.1** gives an exact identity for the signed difference on complete triples at almost every base loop. The right side contains a sum of squares of all the even moments of a corrected distribution of projective normals. **Corollary 3.2** adds a lower bound proportional to the probability of a missed crossing raised to the power 3/2.
* **Theorem 1.2** gives the sharp bound for odd Euler genus closed surfaces with orientation-reversing systole at least π in a uniform Gromov–Hausdorff neighborhood of the round projective plane. **Corollary 4.1** applies this to orientable fillings via the antipodal quotient of the boundary.
* **Section 5** reconstructs the whole quotient from crossing data in a hypothetical limit with vanishing mean positive discrepancy. Figure 1 shows how a sequence of lines recovers distances. **Section 6** computes the local sign on equilateral triangles and allows a consistent choice of either inclination for each ordered pair.

The closed minimum can be smaller than the area of the original filling. To deduce the full orientable conjecture, one still needs to exclude the forced discrepancies. The unrestricted orientable estimate remains [A > 6.224440020976](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845).

## Inputs

The analytic arguments use three earlier research drafts. The [closed extremal construction](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) supplies the isotropic law, regularity, crossing formula and metric approximation. The [fixed segment estimate](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/2c7ed20decf32021cd09c2413d7d13828514d644/issue-163/position/cutting.pdf) supplies the ball estimate in (5.4). The [local antipodal comparison](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/68585e34fe60914dfbd72749fa1435709356aeeb/issue-163/full_hemisphere/hemisphere.pdf) supplies the input for Theorem 1.2.

## Checks

Use Python 3 with SymPy 1.13.3. The script verifies scalar identities and inequalities, the tail recurrence, 1,024 coefficients and 504 exact ordered triples of round lines. The geometric and compactness arguments are in the paper. There is no Lean formalization of these results.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_triangles.py
~~~

The PDF also contains the checker as an attachment. To rebuild with latexmk and the packages in the preamble, including newtx, TikZ and embedfile, use

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build triangles.tex
pdfdetach -save 1 -o build/embedded.py build/triangles.pdf
cmp check_triangles.py build/embedded.py
~~~
