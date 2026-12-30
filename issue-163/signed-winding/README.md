# A spherical projection and signed winding in circle fillings

[Paper](signed-winding.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](signed-winding-source.zip) · [Integer verifier](anc/check.py) · [Checksums](SHA256SUMS)

The general orientable filling area inequality is open. The number 6.23545 in Theorem 8.1 is a ceiling on the output of a particular comparison. The unrestricted lower bound remains strictly above 6.224444164378.

## When the area is at least 2π

Theorem 1.3 applies to every orientable genus. The projection of Theorem 1.1 selects a height z and a moving angle at each point. Write hₙ for the nth residual moment in this angle. For each fixed odd K ≥ 5 there is a positive threshold depending only on K. It suffices that |h₁|/z stay below that threshold and h_K vanish. The other higher moments can be present. More generally (1.8) allows large values on part of the surface and a nonzero Kth moment, subject to an integral bound. Equality forces the marked round hemisphere. The thresholds have not been evaluated.

Theorem 10.1 bounds the signed error in terms of these moments and the slack in the individual label inequalities. Sections 10–13 prove this estimate by coupling adjacent harmonics, counting signed preimages, and using an estimate at the boundary of the disk. Theorem 14.1 gives genuine fillings with h₇ zero for which the angularly averaged Dirichlet integral falls below 2π. Theorem 1.3 still gives the sharp area inequality for these examples. It remains open whether all fillings have an admissible family satisfying (1.8).

## Projection and obstructions

- Theorem 1.1 constructs a global Lipschitz projection by minimizing a function on the plane. Area minus 2π equals an explicit nonnegative integral plus the weighted signed areas of one complex moment along the latitude levels. The formula allows folds and all orientable genera.
- Theorem 4.1 sorts positive and negative preimages of that moment by colatitude. Their paired differences in a logarithmic coordinate give the signed term. Formula (4.7) remains open in general. Section 5 shows why an argument based only on the sign would fail.
- Theorems 6.1 and 7.1 concern quadratic comparisons on rotational trial disks. Every fixed upper bound of order log X on the number of position frequencies up to X leaves a uniform gap. This includes any fixed number of positions, regardless of the chosen indices. The new projection obtains action 2π on all rotational trials by using a measure selected from the full profile.
- Theorem 8.1 uses the four angular polynomial tables, pole masses and radial knots of the joint Fourier certificate. It applies to comparisons with the two properties at the beginning of Section 8. The trial disk has arbitrary spatial Lipschitz constant. Its quadratic integral places no upper bound on the area infimum. Independent global geometric estimates are outside the two properties unless the resulting action passes the same tests.

## Reproduction

From the extracted source ZIP with Python 3.10 or later and a TeX installation including newtx and BibTeX, run

~~~sh
python3 -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The Python program uses only the standard library and integer and rational arithmetic. It checks Section 9. It does not verify the analytic proofs. The manuscript has no embedded scripts and has not been formalized in Lean.

The verifier reads the angular tables [A](anc/poly_A.json), [E](anc/poly_E.json), [U](anc/poly_U.json), [G](anc/poly_G.json) and [the trial](anc/trial.json). The four arrays are byte-for-byte copies of the angular arrays in the joint Fourier certificate. The trial file contains the B, r, pole fields of that certificate and a separate array of 143 rows of 192 deficits. Each row is normalized by (8.2) to impose the first moment exactly. No optimizer is needed to replay the bound.

The last upper endpoint in units of 10⁻¹² is 6235446291911. The published directory also supports a file integrity check with

~~~sh
sha256sum --check SHA256SUMS
~~~
