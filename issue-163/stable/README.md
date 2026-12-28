# Joint Fourier constraints and the stable filling area of the circle

[37-page paper](stable.pdf) · [Source ZIP with certificate](stable-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Verifier](anc/check_fifth.py) · [Checksums](SHA256SUMS)

**Theorem 1.1.** The infimum of areas of orientable isometric fillings of the intrinsic circle of length 2π is strictly greater than **6.224444164378**, with no genus restriction. The gap to 2π is about 0.05874114. The result is computer-assisted and has no Lean formalization.

## The estimate per turn

**Theorem 12.1 and Corollary 12.2.** If the map of the boundary to the circle is nonexpanding for the ambient distance and has total signed degree d ≠ 0, the area divided by |d| is strictly greater than 6.224444164378. This includes multiple boundary components, arbitrary component degrees, and Lipschitz markings. Orientations on the components are induced from the surface.

The action scales with the signed degree. The count of interval endpoints on each regular semicircle gives at least |d| disjoint intervals joining the two antipodal labels. Dividing the two length bounds and the energy by |d| leaves the same numerical test as for one turn. This strengthens the scope of the lower bound. Its numerical value for an ordinary filling is unchanged.

Sections 1–11 give the Fourier and geometric estimates and Section 12 proves the extension. The appendix specifies the exact data and verification. The proof uses 288 endpoint tests and 18,432 controls, 4,804 with the joint fifth-coefficient correction. No new optimization is required.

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
