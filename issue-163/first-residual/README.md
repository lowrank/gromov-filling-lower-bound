# The first residual moment in circle fillings

[Paper, 39 pages](first-residual.pdf) · [Source ZIP](first-residual-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checksums](SHA256SUMS)

The sharp bound for unrestricted orientable fillings is open. The general lower bound remains strictly above 6.224444164378. This paper proves sufficient conditions for area at least 2π, with rigidity, and necessary conditions for any nonround filling of area at most 2π. The arguments allow arbitrary orientable genus.

## From distance profiles to a test on three real variables

Theorem 1.1 assigns a spherical point to each profile. The profile minus the model at this point has a first complex moment h in the angle of the spherical gradient. Write t for colatitude and h = a + ib. Area minus 2π is the sum of a nonnegative integral S and a weighted integral of the signed area traced by h on each level of t.

Theorem 1.3 needs no smallness or vanishing of any higher harmonic. Divide h by sin(t) cos(t) away from the pole and the equator. Let X² be the area integral of the squared modulus of this normalized moment. Let V be the least integrated squared error in predicting its imaginary part from t and its real part, allowing any bounded Borel predictor. The inequality V ≤ X² / 150,000,000 gives area at least 2π + S/2 by Corollary 9.3. The axes may rotate as a function of t.

Corollary 10.2 proves that sufficiently small absolute prediction error already suffices for the unscaled pair (a,b). Proposition 10.5 bounds the possible deficit plus S/8 by a constant times the cube root of that integrated squared error. The absolute threshold and the constant in the cube root bound have not been evaluated.

## Where to check the proof

- Section 6 controls the first and fifth residual energies by S using two integrations by parts and the curvature of the angular frame. The pole fiber is included in the determinants in (6.8) and the curvature formula.
- Section 7 extends control to every boundary label. Section 8 records a separate identity involving all odd harmonics.
- Section 9 deduces the prediction tests. The relative inequality follows directly from the differential identities. The positive absolute threshold also uses the local comparison proved in Appendix A.
- Section 10 gives one signed volume test and its reduction to three polynomials of finitely many ordinary Fourier coefficients. Theorem 10.3 forces negative winding on most of the same disk throughout an interval. Corollary 10.4 gives a finite family of tests. The polynomial degree and the size of the list are unspecified.
- Section 11 treats a periodic half-plane model under explicit first and second variation hypotheses. The general filling argument does not assume that fillings have this model as a limit.

## Build

Extract the ZIP to an empty directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

The source consists of main.tex and references.bib. The proofs are analytic. There are no ancillary scripts or numerical certificates. The paper has not been formalized in Lean. To check the complete release, run the following from the directory containing all six files.

~~~sh
sha256sum --check SHA256SUMS
~~~
