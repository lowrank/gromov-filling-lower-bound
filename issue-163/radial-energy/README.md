# Radial energy and holomorphic moments in the filling area of the circle

[30-page paper](radial-energy.pdf) · [Source ZIP with certificate](radial-energy-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Verifier](anc/check_anti.py) · [Checksums](SHA256SUMS)

**Theorem 1.1.** The infimum of the areas of compact connected orientable Riemannian surfaces whose entire boundary is the isometrically embedded intrinsic circle of length 2π is strictly greater than **6.224440147550**, in arbitrary genus. The sharp 2π inequality remains open. The proof is computer-assisted and has no Lean formalization.

## What changed

The previous bound of 6.224440020976 used the same 160 positive odd Fourier frequencies and the same 144 initial intervals. The improvement is 0.000000126574 in the stated lower bound. It comes from retaining a nonnegative quadratic form in the first derivatives and estimating its integral by the lengths of lifted semicircles.

* **Theorem 9.1** maps the inner part of the filling to a hemisphere. The rest maps to the equator. One length estimate uses opposite phases on the cutoff level. The second uses the full marked boundary and the exact angular average for a differential of rank one. Their combination bounds the energy even when the exterior area is unknown.
* **Proposition 9.2** subtracts an upper matrix for the conformal defect before the last elimination. The modified boundary integral alone exceeds 6.224439982601. For areas at most 6.224440148 the defect exceeds 0.027499788. Together these bounds give Theorem 1.1 with a uniform margin.
* **Theorem 9.3** gives a separate way to combine levels. A rotation depending on radius cancels the mixed radial and angular term. In the resulting coordinate, the same probability density, the squared hyperbolic secant, weights the excess at every cutoff on an infinite interval. Remark 9.4 gives the extra term on a finite interval. No assumption on this interval is used for Theorem 1.1.

## Reproduction

Use Python 3.10 or later and the standard library. Extract the source ZIP or use this directory. To verify the full bound run

~~~sh
cd anc
python3 -B check_anti.py 4
~~~

The argument gives the worker count for the 288 endpoint matrices. It can be omitted for one worker. The script recomputes the matrices from the JSON files and checks 18,432 modified cubic controls. The last four lines are

~~~text
Lower action in units of 1e-12 6224439982601
Inner excess in units of 1e-9 27499788
Improved bound in units of 1e-12 6224440147550
Strict lower bound in units of 1e-12 6224440147550
~~~

To build the paper from the directory containing main.tex, run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

For the two comparison bounds in Table 1, run the following from the same directory.

~~~sh
python3 -B anc/trace.py anc --cell
(cd anc && python3 -B check_harmonic.py 4)
~~~

The first command checks the recorded integrals and a worked example. The second repeats the full calculation for Table 1. The new theorem requires the separate check_anti.py calculation above.

The standalone source ZIP contains main.tex and references.bib with seven scripts and twelve JSON files under anc/. No file exceeds 4 MiB. The SHA-256 digest of the twelve JSON files concatenated in ASCII filename order is e73d567f4806670e3da40b24538eef775c1b0f6407df7fb038ddd30c275afdd6. This is also printed in Appendix A. To check all the distributed files from this repository directory, run

~~~sh
sha256sum --check SHA256SUMS
~~~
