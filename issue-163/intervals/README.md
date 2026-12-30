# Crossings and maximizing intervals in the circle filling problem

[Paper, 85 pages](intervals.pdf) · [Source ZIP](intervals-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Arithmetic checks](anc/check.py) · [Checksums](SHA256SUMS)

The problem is to bound the area A of a smooth orientable filling of a circle of length 2π with its intrinsic distances preserved, in any genus. The unrestricted comparison with the hemisphere remains open.

## Where to start

- **Sections 24 and 27** give a comparison based on the largest drop of a boundary profile after subtracting a price times interval length. This works with arbitrary admissible profiles. Integrating up to a variable cutoff gives a radial coordinate. Equation (27.7) has a scalar error and a geometric error. The latter only counts disjoint maximizing arcs and the boundary of the region of positive drops, below the cutoff.
- **Theorem 27.1** allows a different radial normalization on every surface. If the areas are at most 2π and both errors in the hypotheses tend to zero, the profile area measures converge to spherical area, and the normalizations converge uniformly to the spherical function. The theorem gives no numerical value for the two absolute constants in (27.1).
- **Theorem 28.1** proves A + 12T > 6.31897. At each price, T counts the weighted length on the surface of the exceptional set defined at the start of Section 28. If every nonzero profile has label Lipschitz constant one, only disjoint maximizing intervals count. Within that class zero exceptional length at almost every price gives A > 6.31897. The spherical family itself has T = π²/2. The corrected inequality does not raise the general numerical lower bound.
- **Sections 25 and 26** treat families admitting a continuous choice of a cut with equal maximal one-sided slopes. They prove an area identity and recover the hemisphere profiles from a family of equations in the price variable.

## Paths and gradients

Sections 1–16 include the proofs of the limiting area results used here. Sections 17–23 retain the initial label and count transverse meetings with integer multiplicity. In particular, Proposition 18.2 gives an exact formula on a set of visits of full measure, and Proposition 20.1 optimizes the exponent of the stated radial estimate up to the boundary.

Theorem 22.1 proves the sharp inequality under continuous angular ordering of the unit evaluation covectors with integrable winding. Multiple turns are allowed initially. An intersection estimate forces exactly one turn and one sheet almost everywhere. By Theorem 23.1 a smaller infimum would force excess gradient variation on one fixed finite grid for every sufficiently close minimizer. The argument does not compute the grid size.

## Verification

After extracting the source ZIP, run the following commands with TeX Live and standard Python 3.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The script checks the rational comparisons in Proposition 20.1 and Theorem 28.1. All mathematical arguments are in the paper. The proof has not been formalized in Lean. To verify the files of this directory run `sha256sum -c SHA256SUMS`.
