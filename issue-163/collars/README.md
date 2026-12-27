# Boundary collars and odd functions in the filling problem for the circle

[Twelve-page paper](collars.pdf) · [LaTeX source](collars.tex) · [Exact checks](check_collars.py) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The intrinsic circle has length 2π. All three main constants are positive and independent of genus. Their numerical values are unknown. The [unrestricted orientable lower bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains A > 6.224440020976.

## Results

* **Theorem 1.1** concerns an orientable isometric filling of area at most 2π that is not the round hemisphere. At some radius t between 0 and π/2, its boundary neighborhood must have area at least 2π(sin t + ε) for an absolute ε > 0. Proposition 3.1 gives a weighted test using the full distribution. Corollary 3.2 gives a limiting inequality when the positive excess is integrable against the inverse fourth power of sin t in the variable sin t.
* **Theorem 1.2** concerns any nonround closed surface of odd Euler genus with area at most 2π on which orientation-reversing loops have length at least π. On its orientation double, each odd 1-Lipschitz function h in the range [−π/2, π/2] must have some band |h| ≤ t whose area exceeds 4π sin t by an absolute positive amount. One can take h to be signed distance to a separator, truncated at π/2 in absolute value.
* **Theorem 1.3** uses ordinary normalized area on the orientation double of the strict closed minimum that a counterexample to the orientable conjecture would produce. There the mean of sin² h is at most 1/3 − εₘ for every odd 1-Lipschitz function, including the half differences of distances to antipodal pairs. The gap stays positive even as the closed area tends to 2π. Corollary 7.1 allows a small loss in the odd Poincaré inequality.

## Method and dependencies

The signed area of the first Fourier projection couples different distances to the boundary. A logarithmic weight regularizes the singular equality condition at the equator. Its error integrates to at most 1/log(1 + 1/a), while the area weight stays at least one. Thus a one-sided scalar distribution bound controls the full family of profiles.

On a closed surface the proof first minimizes a penalized area in the sense of infima. A simultaneous cut on disjoint balls controls the total area at thin points. A Gaussian perturbation then supplies an almost isometric equator. After the signed area step a second cut removes large profile errors. The resulting map to the sphere meets the hypotheses of the previous local comparison.

The main inputs are the [local hemisphere paper](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/68585e34fe60914dfbd72749fa1435709356aeeb/issue-163/full_hemisphere/hemisphere.pdf), the [closed extremal construction](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) and the [crossing identity](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/d7dc8165a50bac2ab0763b624134ca1d09dfac5d/issue-163/triangles/triangles.pdf). The proof also uses the zero set and interval arguments in [Random zero sets](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/db9760d90183a3980d6d66c6dd55e1a6dade46f0/issue-163/tubes/tubes.pdf). The earlier [spectral result](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/e51f1ecddfe5eca0ffb14cfd5feeae945ca1068b/issue-163/spectral/spectral.pdf) uses a modified area density.

## Verification

The Python script checks scalar identities and estimates including the logarithmic remainder, signed area identity, cutting constants and interval test. The geometric and analytic proofs are given in the paper. They have no Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.13.3
.venv/bin/python -B check_collars.py
~~~

To rebuild the PDF with latexmk, newtx, embedfile and the other packages in the preamble, and compare its attachment with the standalone checker, use

~~~sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build collars.tex
pdfdetach -save 1 -o build/embedded.py build/collars.pdf
cmp check_collars.py build/embedded.py
~~~
