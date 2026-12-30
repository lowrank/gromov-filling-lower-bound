# A strict gap for pairwise area comparisons in circle fillings

[Paper, 12 pages](pairwise-area.pdf) · [Source ZIP](pairwise-area-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checksums](SHA256SUMS)

## What the gap means

Each summand multiplies the oriented area of two distance coordinates by a weight depending on those two labels and values. The sum must have pointwise density at most one. **Theorem 1.1** bounds the action of every such finite comparison by 2π − c for one absolute c > 0, allowing arbitrarily many labels and weights of either sign. No numerical value for c is claimed.

**Theorem 1.2** identifies the supremum with a minimum mass. One measure of mass below 2π, with jointly measurable unit vectors and 1-Lipschitz antiperiodic profiles, satisfies all the signed area identities for all pairs at once. The measure has no asserted realization by a surface. In particular this gives no counterexample to the filling conjecture.

**Theorem 1.3** covers integrals over pairs under the stated integrability and interior boundedness assumptions. It suffices to require the pointwise inequality for the canonical half-differences of opposite boundary distances on actual smooth orientable fillings of area at most 2π + η, for any fixed η > 0.

## How the proof works

- Near equality on the hemisphere forces a distribution of the first variation. Section 3 transports each pair separately along spherical coordinates, with estimates uniform in the number of labels.
- Sections 4–6 move the tent values toward zero and use perpendicular vectors on opposite slopes. The limiting test is at least (2 + 2 log 2)/π, about 1.07789, although the assumed pointwise inequality bounds it by one. This number is a contradiction in the near-equality argument. It is not a computed value of the optimal action.
- Section 7 proves the minimum mass identity by separation and a measurable extension of the directions. Section 8 shows why restricting pointwise tests to genuine distances leaves the same gap. Thin tubes realize the directions locally, and the signed area integrals pass to the limit even for Borel weights.

The result leaves open comparisons whose coefficients depend jointly on additional labels and methods using information from several points of the surface.

## Reproduction

Extract the two files in the source ZIP and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

To verify all files in this release directory run

~~~sh
sha256sum --check SHA256SUMS
~~~

These are analytic proofs with no numerical certificate or Lean formalization.
