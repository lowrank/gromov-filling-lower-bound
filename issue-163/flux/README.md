# Signed areas of cuts and the filling area of the circle

[18-page proof and figures](flux.pdf) · [LaTeX](flux.tex) · [Exact polygonal tests](check_flux.py) · [Sample data](example.json) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The comparison concerns compact orientable isometric fillings of the circle of length 2π. The genus is arbitrary. The [unconditional bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**. The thresholds below are existential.

## Main results

Cut along disjoint interior circles so that the cut surface is connected of genus zero. In normalized circular coordinates each cut has two holes. The two counterclockwise boundaries trace the same curve of distance values with opposite orientations.

* **Theorem 1.1** gives the sharp 2π and rigidity for sufficiently short individual cuts with bounded sum of squared lengths and sufficiently small sum of their projected signed areas in absolute value. For each cut take the largest absolute signed area over pairs from one fixed grid of boundary labels. The test uses data on the original surface.
* **Theorem 1.2** permits subtraction between different cuts. It uses the two positions of each loop and the profile value at a point on it. A sufficient special case, for bounded sum of squared lengths and sufficiently small largest length, is that the sum of squared lengths weighted by the separation of the two centers is sufficiently small.
* **Theorems 1.3 and 6.1** describe what can go wrong in a sequence of nonround fillings of area at most 2π with bounded sum of squared lengths and maximum length tending to zero. A fixed amount of area must be accounted for by point concentrations of the cut data or by coincident sheets of opposite orientation. Theorem 6.1 counts only pairs whose distance in the original surfaces tends to zero. Corollary 4.2 also requires a positive absolutely continuous part in the limiting distribution of unsigned cut areas over the parameter disk.
* **Theorem 7.1** is independent of the length hypotheses. A sufficiently small sum of the normalized hole radii times the respective boundary diameters in the original surface suffices. It also applies to an embedded planar part containing the marked boundary.

The disk argument adapts the [previous cut comparison](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/d46a1357b1adbaf6f366346a6ea7e8544969f0ec/issue-163/barrier/barrier.pdf) to a fixed finite set of labels and Sobolev limits. It uses the earlier [local hemisphere theorem](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/dbbb07a24467dce639047e3c229ec5e4865ffc2d/issue-163/full_hemisphere/hemisphere.pdf), specifically Theorem 8.1. The paper is a research draft. There is no Lean formalization of these arguments.

## Reproduce the finite checks

Use Python 3.9 or newer with the standard library. The script checks determinant identities, cone signs, a multiplicity count and the bounded Lipschitz norm of the signed measures for rational polygonal data. It checks a feasible flow and a matching potential exactly. The examples in Section 8 are synthetic data and make no geometric realization claim.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_flux.py
python3 -B check_flux.py --cuts example.json
~~~

| Cuts | Sum of largest absolute areas | Direct matching cost | Optimal signed test |
|---:|---:|---:|---:|
| 2 | 1/8 | 1/8 | 1/64 |
| 8 | 1/8 | 1/8 | 1/128 |
| 18 | 1/8 | 1/8 | 1/192 |
| 32 | 1/8 | 1/8 | 1/256 |

For a small custom example, give a JSON list of cuts with keys `plus`, `minus` and `loop`. Each center is a pair of Cartesian coordinates in the open unit disk. The loop lists the successive vertices in the profile coordinates, starting at the chosen base point and oriented for the plus copy. The final edge back to the first vertex is implicit. Fractions such as `"1/8"`, integers and decimal literals are read exactly. The metric for the signed test is the sum of the maximum norms in the two factors, truncated at 2 for the flow. The program does not uniformize a surface, validate geometric assumptions or compute the unknown comparison thresholds.

## Rebuild the PDF

Use latexmk with the packages listed in the preamble, including newtx, TikZ and embedfile. The PDF contains a copy of the checker.

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build flux.tex
pdfdetach -save 1 -o build/embedded.py build/flux.pdf
cmp check_flux.py build/embedded.py
~~~
