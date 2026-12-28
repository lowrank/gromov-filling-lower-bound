# Signed Fourier volumes and harmonic energy for the filling area of the circle

[Paper](energy.pdf) · [Source ZIP](energy-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

The surface is a compact connected oriented Riemannian surface of arbitrary genus. Its entire boundary is the intrinsic circle of length 2π, with no shortcuts. The paper proves three analytic results.

* **Theorem 1.1** gives a single signed linear combination of finitely many Fourier volumes with a positive gap on every nonround filling of area at most 2π. Theorem 7.3 confines this test to profiles separated from their reflections. Theorem 8.1 replaces label integrals by finitely many samples.
* **Theorem 1.2** characterizes sequences with area tending to 2π and harmonic energy tending to π. Equivalently, every fixed signed volume tends to zero. The geometric conclusion is uniform convergence of marked distances on subsets of asymptotically full area, with images becoming dense in the hemisphere. Distances on the subsets are measured in the full surfaces.
* **Theorem 1.3** shows that a nonround filling of area at most 2π would require a uniform excess above π in the joint Dirichlet energy of the harmonic extensions of cosine and sine. Section 11 gives the energy argument directly, including the weighted estimate (11.1). Appendices A–H supply the local area comparison.

The Fourier coefficients of the separating form and the local comparison radius are not evaluated. The sharp unrestricted inequality is open. The [unconditional orientable bound](../hexagon/orientable.pdf) remains A > 6.224440020976. The [earlier signed volume paper](../hexagon/orbits.pdf) gives quantitative estimates at fixed deficits.

## Building the paper

The ZIP contains just main.tex and references.bib. There are no embedded files, verification scripts or numerical certificates in this paper. Use a TeX distribution with latexmk, pdfLaTeX, BibTeX, amsart and the newtx fonts. From this directory run

~~~sh
sha256sum --check SHA256SUMS
unzip -q energy-source.zip -d energy-build
cd energy-build
latexmk -pdf -halt-on-error main.tex
~~~

The output is main.pdf. The proof is a mathematical argument and has not been formalized in Lean.
