# Angular occupation by shortest one-sided loops

[Main paper](atomless.pdf) · [Directional variation](directional.pdf) · [All five papers, sources and checker](../noatoms.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The unrestricted orientable filling bound remains [strictly above 6.224080170559](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8082201103). The sharp value 2π remains open.

## What a counterexample would require

Start with [the closed extremal problem](https://github.com/lowrank/gromov-filling-lower-bound/blob/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf). An orientable isometric filling of the intrinsic circle of length 2π with smaller area than the hemisphere would produce an extremal metric on a closed nonorientable surface. The minimization takes place in a larger class. Its area C is at most the area of the hypothesized filling. The numerical lower bound for fillings does not automatically apply to C.

At a typical point x, sample an unoriented tangent line from the conditional occupation law of the shortest loops. Use uniform angular probability as reference measure and write g for the density of the absolutely continuous part. The main theorem excludes every angular atom, even in a mixture with other types of mass. Almost every point must have singular continuous mass or a density with at least the tail in Theorem 5.1. Neither possibility has been excluded.

| Part of the [main paper](atomless.tex) | Result |
|---|---|
| Sections 2–3 | A logarithmic derivative estimate along sampled loops propagates any atomic mass. The intersection of nearby loops in the same mod-two class rules it out. |
| Section 4 | Almost every loop stays in the singular part or carries a constant positive value of g almost everywhere along it. |
| Section 5 | On any typical fiber without singular mass, a truncated second moment grows at least logarithmically, with a coefficient given by the first nonzero angular moment. |
| Section 6 | Reweighting whole loops by the reciprocal density gives a conditional area bound. |
| Section 7 | Sharp examples for individual fibers, a common positivity set for different optimal laws and a restriction on the images of their analytic transforms. |

Let L be the normalized area average of the fraction of directions with g positive. Theorem 6.1 gives

~~~math
\frac{C}{2\pi} L^2 \ge L-\frac{\sin(\pi L)}{\pi}.
~~~

For example, if C is at most 6.231422973, the mean fraction where g vanishes exceeds 8.946%. This measures zero density, which need not imply a gap in the topological support. The test is vacuous when L is zero.

## Companion papers

- [Directional second variation](directional.pdf) supplies the index inequality used in Section 2. The normal displacement may depend on the tangent direction even though the length factor has only one weak derivative in L².
- [Angular level sets and tails](spectra.pdf) proves directional moment bounds and determines the limiting tail measure for densities in weak L². Its equality classification and Proposition 7.2 of the main paper exclude simultaneous sharpness of the tail bound at almost every point.
- [Rotating variations](rotating.pdf) proves additional regularity of the metric, including exponential integrability of the eighth power of the length factor.
- [Finite direction sets](finite.pdf) gives a separate argument excluding at most k + 1 directions almost everywhere, where k is the first positive index with nonzero projective moment. This argument avoids the directional index inequality.

## Verification

From the extracted directory run the following commands. Python 3.9 or newer with its standard library suffices for the numerical checks. The TeX sources use pdfLaTeX, including the newtx fonts.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_angular.py
latexmk -pdf -interaction=nonstopmode -halt-on-error atomless.tex directional.tex rotating.tex spectra.tex finite.tex
~~~

The [checker](check_angular.py) uses rational intervals for π and sine to enclose the thresholds in the area test. It also checks a model coefficient and the numerical absorption constants in the proof. The analytic arguments are written proofs. They have not been formalized in Lean.
