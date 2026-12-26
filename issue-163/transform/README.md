# A spherical projection and three angular obstructions

[Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Main theorem](transfer.pdf) · [Four papers, sources and checks](../transform.zip)

The [unconditional orientable bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) for the intrinsic circle of length 2π remains **A > 6.224408145006**. The new comparisons hold in arbitrary genus. They give necessary conditions on an area deficit and sufficient conditions for the sharp bound. We do not know that every filling satisfies one of the sufficient conditions.

## Main result

For each point of a filling take the function F of a boundary label a given by half the distance to the antipode of a minus half the distance to a. Find the point y on the comparison hemisphere where the error F − Fᵧ has zero first harmonic when measured in the directions of the spherical gradients at y. This determines y uniquely. Write hₖ for the remaining complex Fourier coefficients in that angular variable, normalized as in equation (1.2) of the main paper. These differ from the coefficients in the ordinary boundary parameter.

The area deficit 2π − A is bounded above separately by energies of the third, fifth and seventh harmonics. The fifth estimate uses only the region where the third is also present. The seventh estimate uses only the region where the fifth is also present. The argument uses derivatives of profiles on one surface and includes folds of the map to the hemisphere.

- If any one of the three harmonics vanishes almost everywhere, then A ≥ 2π.
- The same conclusion holds if the fifth harmonic has magnitude at most three eighths of the third almost everywhere.
- If A ≤ 6.22441, the region where the third is nonzero and the fifth exceeds that proportion has area greater than 0.2445. The third and fifth must both be present on a region of area greater than 0.4238. The fifth and seventh must both be present on a region of area greater than 0.2903. The regions can overlap. These conditions alone do not imply an area deficit.

## Reading guide

1. [Three simultaneous obstructions](transfer.pdf) · [TeX](transfer.tex) · [Checker](check_transfer.py). Theorem 1.1 gives the energy estimates. Section 2 describes the admissible profiles at every fixed latitude by a holomorphic function taking values in the unit disk. This gives the exact range of the fifth coefficient for each third coefficient. Proposition 3.1 determines the sharp Lipschitz constant of the projection, (2+π)/(6−π). Sections 4 and 5 give the two exact differentials and the estimates. Corollary 6.1 bounds the required areas.
2. [The global spherical projection](gauge.pdf) · [TeX](gauge.tex) · [Checker](check_gauge.py). This gives existence, uniqueness and regularity for all profiles and proves the moving Fourier equations used in the main theorem. The last section gives a separate comparison involving the harmonics of indices 5, 9, 13 and so on.
3. [From cut points to antipodes](current.pdf) · [TeX](current.tex). A ray followed to its cut point can be completed by jumps of shortest paths. The completed current and a boundary semicircle bound a sublevel set of the label derivative of distance. These regions are nested in the incoming momentum. The paper also gives a convex comparison for return times. When total travel beyond the cut tends to zero, a persistent area deficit forces positive incoming mass at arbitrarily short return times. This uses the [earlier jump analysis](https://github.com/lowrank/gromov-filling-lower-bound/blob/517e677880f4fbaeacbc4ec0e55c557eda2a7a30/issue-163/rays/jumps.pdf).
4. [Large cycle areas on smooth fillings](channels.pdf) · [TeX](channels.tex) · [Checker](check_channels.py). Smooth fillings in genera 3n approach the area of the hemisphere from above while the excess of the signed area of the polygon of minimizing directions approaches 4n on a small disk. The directions can cover almost the entire tangent circle there. This proves geometric sharpness of the pointwise coefficient in the [cycle estimate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8097395449).

## Verification

Run the following commands from the extracted transform directory with Python 3.10 or later and its standard library.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_gauge.py
python3 -B check_transfer.py
python3 -B check_channels.py
~~~

The programs use rational arithmetic for the constants, the polynomial factorization and test families for the differential identities. They include twelve tests of the two-term primitive and three tests of the earlier covariance identities. The geometric arguments are analytic research proofs. They have no Lean formalizations.

To rebuild run [make_pdfs.sh](make_pdfs.sh) with Bash, latexmk, TeX including New TX fonts, and pdfdetach. It checks all four embedded Python attachments byte for byte. The main PDF contains both scripts needed for its checks. Verify distributed hashes before rebuilding, since PDF timestamps can change.
