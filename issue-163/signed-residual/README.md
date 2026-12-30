# Signed residual moments and the area of folded circle fillings

[Paper, 56 pages](signed-residual.pdf) · [Source ZIP](signed-residual-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Arithmetic check](anc/check.py) · [Checksums](SHA256SUMS)

The paper gives sufficient conditions for the sharp bound 2π and necessary conditions on a possible counterexample of arbitrary orientable genus. The general lower bound remains strictly above 6.224444164378. The full conjecture is open.

## The cost of a fold

Theorem 1.1 associates a degree one map y to the hemisphere to each admissible family of profiles. The canonical family is half the difference of the distances to opposite labels. The first Fourier coefficient of the difference between a profile and its model is h, in the angle of the spherical gradient. On a regular fiber take the sum of h on positive sheets minus its sum on negative sheets.

**Theorem 12.1** shows that if this signed sum vanishes almost everywhere, then area is at least 2π plus 1/250 of the spherical area covered at least three times. Equality at 2π forces the marked round hemisphere. The sheets may have different profiles. A finite set of weak tests of the signed sum with a positive tolerance also suffices for the sharp comparison. The size of the set and tolerance have not been evaluated.

- Lemma 12.2 uses Schwarz–Pick at two points of a disk to bound the reciprocal Jacobian. Choose a different affine bound for each orientation. In (12.12) the constant terms sum to at least 2 × 0.426 + 0.152 = 1.004 on a multiple fiber. The linear terms cancel under the hypothesis.
- Section 12.3 treats weak limits using bounded variation of signed fiber sums and a Stokes argument at h = 0. This uses the absolute test of Corollary 10.2 and the local comparison in Appendix A.
- Theorem 13.1 gives a second way to test the hypothesis. In a new latitude coordinate the equation coupling the first and third moments becomes a Cauchy–Riemann equation on an infinite cylinder. Its source is the pushforward of the second angular coefficient in (13.1). The estimates in (13.2) and (13.3) bound the varying and average parts of the signed sum. This argument includes rank-one points of the projection.
- Theorem 14.1 uses higher adjacent moments and the distance of the signed profile to the set of antiperiodic 1-Lipschitz functions. Theorem 15.1 gives a finite obstruction in terms of distances. Corollary 15.3 gives a test by independent samples. The sample size is uniform in the genus and has not been computed.

The remaining step for the cylinder approach is to control the source for some admissible family on every hypothetical filling of area below 2π. The inversion alone gives no such smallness.

## Reproduction

The ZIP contains main.tex and references.bib. Extract them in an empty directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

The paper gives the full rational computation rule and table. The optional standalone check uses exact rational interpolation to reproduce all entries, the Taylor comparison and the three-sheet sum. It does not check the geometric arguments. Run these commands in the complete release directory with Python 3.8 or later.

~~~sh
python3 -B anc/check.py
sha256sum --check SHA256SUMS
~~~

The proofs have not been formalized in Lean.
