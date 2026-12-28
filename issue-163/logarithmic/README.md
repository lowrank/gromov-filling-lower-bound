# Sharp logarithmic estimates for nonlinear Fourier projections in circle fillings

[15-page paper](logarithmic.pdf) · [Source ZIP](logarithmic-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

An admissible family has the prescribed tent boundary values, is antiperiodic in the label and is 1-Lipschitz separately in the surface point and the label. This includes half-differences of distances to antipodal boundary points. For such families area minus 2π is the sum of nonnegative metric slack S, twice the weighted negative-frequency energy q, and twice a signed mixed term T.

**Theorem 1.1 gives the sharp orders as q tends to zero** in this class. With N the integrated squared projection error of Proposition 2.4, the upper bounds are

~~~math
N\le Cq\log^2(e/q),\qquad |T|\le Cq\log(e/q).
~~~

* Lemma 3.2 uses the sign of the angular derivative error to compare nearby angular scales.
* Lemma 4.1 constructs an analytic multiplier to approximate the height at each scale. Section 5 uses Stokes with a weight comparable to the height times its logarithm. Theorem 6.1 proves the upper bounds for every genus.
* Theorem 7.1 constructs admissible families on conformal disks for which −T divided by q log(e/q) tends to 1/24 and N divided by q log²(e/q) tends to 1/432. A second sequence approaches equality in the signed Cauchy–Schwarz bound for each positive limiting ratio of the energies. These constants describe examples. The optimal constants in the inequalities are unknown.
* Proposition 7.2 quantifies how the spatial Lipschitz slack compensates for this loss in the constructed examples.

The examples do not assert that the profiles are canonical distances. Their metrics dominate the round metric, and their areas exceed 2π. Whether the specific distance functions admit stronger bounds remains open.

This paper is independent of the [computer-assisted area bound](../joint-fifth/joint-fifth.pdf). It uses no numerical certificate and has no Lean formalization. The source archive contains only main.tex and references.bib. Extract them in one directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

From this repository directory the distributed files can be checked with `sha256sum --check SHA256SUMS`.
