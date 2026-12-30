# Signed moments and ray equations in circle fillings

[Paper, 69 pages](ray-equations.pdf) · [Source ZIP](ray-equations-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Arithmetic check](anc/check.py) · [Checksums](SHA256SUMS)

This paper treats orientable isometric fillings of the intrinsic circle of circumference 2π. Sections 1–15 develop the signed residual method. Sections 16–19 extend the sharp criteria and the equations for neighboring angular Fourier coefficients. All the geometric arguments are included. The unrestricted inequality remains open.

## The signed first moment

Each admissible family of profiles gives a degree one map to the hemisphere. For each regular value add the first complex residual moment on the positive sheets and subtract it on the negative sheets.

- Theorem 12.1 requires this signed sum to vanish. The gain above 2π is at least 1/250 times the spherical area covered by three or more sheets. Section 13 recovers the signed sum from an equation on an infinite cylinder.
- Theorem 16.1 allows nonzero signed sums. Write t for colatitude, θ for longitude, ρ for horizontal radius, z for height and h for the signed sum. The functions X = ρ Re h / z and Y = Im h enter the following sufficient condition, interpreted in distributions.

~~~math
 \partial_\theta X=0,\qquad
 \frac z\rho\partial_t X+\frac1\rho\partial_\theta Y
 \le \frac1{500}+\min\{2X/5,3X/5\}.
~~~

Under this condition the gain is at least 1/1000 times the spherical area covered by three or more sheets. Equality with 2π forces the marked round hemisphere. The longitude mean of Y is free. Corollary 16.3 also gives a lower bound without these conditions.

## Neighboring moments

- Theorem 17.1 uses one fixed small modification of the input profiles. In the plane of central projection a polynomial recursion terminates after finitely many steps for each polynomial test. This yields finitely many tests of higher adjacent moments with no bound on sheet multiplicity or on the spread of the signed profiles. The constants are existential.
- Theorem 18.1 treats the exact homogeneous equations for the original distance family and its mixtures with any admissible family in which the distance family has positive weight. Propagation to the equator forces the signed profile to equal the spherical one. The sharp comparison follows.
- Section 19 shortens the metric conformally where the sum of opposite distances exceeds π for all boundary labels. A separate formula contracts each individual distance coordinate while preserving the admissibility conditions.

The estimates do not prove that the required moment conditions hold on every filling or minimizing sequence.

## Reproduction

The ZIP contains main.tex and references.bib. Extract in an empty directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

The table of rational bounds in Lemma 12.2 is derived in the paper. A separate optional Python 3.8+ script checks its entries by exact rational interpolation, the Taylor comparison and the three-sheet sum. It does not verify the geometric proofs, which have not been formalized in Lean. In the complete release directory run

~~~sh
python3 -B anc/check.py
sha256sum --check SHA256SUMS
~~~
