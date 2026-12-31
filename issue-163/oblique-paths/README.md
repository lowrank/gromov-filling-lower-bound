# Oblique paths and folded lines for circle fillings

[Paper, 17 pages](oblique-paths.pdf) · [Source ZIP](oblique-paths-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checks](anc/check.py) · [Checksums](SHA256SUMS)

Identify antipodes of an orientable filling of the intrinsic circle of circumference 2π. On the resulting closed surface every orientation-reversing loop has length at least π. Let P be the infimum of areas in the given conformal class under that loop condition. The proofs allow arbitrary positive continuous conformal length factors. The genus is that of the orientable surface obtained by cutting the characteristic circle.

## Results

- Theorem 1.1 gives P > 2π at every height for all four genus-two diagrams obtained by reflecting eight equal intervals in pairs at the top of the cylinder. The bottom identifies antipodes. In diagrams B, C and D it gives P ≥ 2π[1 + 0.07(1 − tanh T)]. In diagram A the strict gap is for each fixed class.
- Theorems 1.2 and 10.1 give P > 2π for the eight-sheet constructions over a spherical triangle. The branch values can be prescribed anywhere in its interior subject to the transition rules in Section 10. Proposition 11.1 proves real rank four for the genus-two deformation at a common branch value. The orientation doubles are nonhyperelliptic there and in a neighborhood.
- Theorem 1.3 gives the same explicit area estimate as in B, C and D in any genus when the sum of the transverse half-widths, each capped at 9π/80, is at least 9π/40. In particular four half-widths of 9π/160 suffice. Proposition 5.1 also permits displaced arcs for T ≥ 17/20.

Both A and B have only even regular vertical returns. The moving intervals in Figure 1 handle B. For A, Figure 2 explains how to fold to a triangle. Sections 8 and 10 show how to lift a folded projective line through all eight sheets simultaneously. Section 11 distinguishes motions of the two branch values by evaluating quadratic differentials on the elliptic quotient.

The paper leaves the general genus-two filling area comparison open. In general the upper edge lengths need not be equal and the cylinder can have as many as nine edge pairs.

## Verification

From the extracted source directory run

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The Python 3 script uses the standard library. It enumerates all 105 labeled pairings, checks the rational estimates and the interval choices, and verifies the sheet transitions, corner cycles and simultaneous switches. It checks all 4096 reduced crossing patterns of Section 10 on all eight starting sheets. The reductions and geometric arguments, including the conformal rank calculation, are proved in the paper. The checks are independent of the proof and the work has no Lean formalization.

The ZIP contains the paper source, the bibliography and the separate checking script. From the complete publication directory one can also run `sha256sum --check SHA256SUMS`.
