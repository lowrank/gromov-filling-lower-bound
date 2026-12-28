# Joint Fourier constraints in the filling area of the circle

[35-page paper](joint-fifth.pdf) · [Source ZIP with certificate](joint-fifth-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Verifier](anc/check_fifth.py) · [Checksums](SHA256SUMS)

**Theorem 1.1.** The infimum of areas of orientable isometric fillings of the intrinsic circle of length 2π is strictly greater than **6.224444164378**, with no genus restriction. The gap to 2π is about 0.05874114. The result is computer-assisted and has no Lean formalization.

## What changed

The [radial energy estimate](../radial-energy/radial-energy.pdf) gave 6.224440147550, reproduced in Proposition 9.3 here. The increase of 0.000004016828 uses the same 160 positive odd frequencies, angular weights, 144 initial intervals, 32 subdivisions per interval, 240 polygon sides and 288 endpoint matrices.

* Lemma 10.1 constrains the fifth coefficient given the first and third coefficients. Its conditional radius vanishes on the boundary of the disk for the third coefficient.
* Proposition 10.2 proves that the joint range at the actual radius is exact for an individual profile. It also gives a constraint on spatial gradients at equality which is unused by the certificate.
* Lemma 10.3 controls the full position disk by a matrix Laplacian estimate and the minimum principle. Section 10.3 uses the resulting test for 4,804 of the 18,432 cubic controls.
* Proposition 10.5 extends the method to arbitrary finite signed combinations of odd coefficients using one disk. Lemma 10.6 gives a refinement based on positivity on the circle. The numerical bound needs neither generalization.

The [companion paper](../logarithmic/logarithmic.pdf) determines the sharp orders of two terms in a different nonlinear Fourier identity.

## Reproduction

Extract the ZIP. In the directory containing main.tex run

~~~sh
latexmk -pdf -halt-on-error main.tex
(cd anc && python3 -B check_fifth.py 4)
~~~

Use Python 3.10 or later and the standard library. The optional argument is the number of workers for the 288 endpoint calculations. The last four lines are

~~~text
Lower action in units of 1e-12 6224443999490
Inner excess in units of 1e-9 27489602
Improved bound in units of 1e-12 6224444164378
Strict lower bound in units of 1e-12 6224444164378
~~~

The program recomputes every control. The two other optional checks `check_harmonic.py` and `check_anti.py` in anc/ reproduce Table 1 and Proposition 9.3, respectively. For the worked example run `python3 -B anc/trace.py anc --cell` from the source root.

The source ZIP contains main.tex and references.bib with eight Python scripts and thirteen JSON files in anc/. No member exceeds 4 MiB. The SHA-256 digest of the concatenated JSON files in ASCII filename order is dc4e05e01eb14c207c3dbe5c72dbedafe48b86e48556bf7ca5d74a676e8041d4. From this repository directory use `sha256sum --check SHA256SUMS` to check all distributed files.
