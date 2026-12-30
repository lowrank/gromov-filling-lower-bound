# Area and orientation in limits of circle fillings

[Paper, 52 pages](area-limits.pdf) · [Source ZIP](area-limits-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Checksums](SHA256SUMS)

A filling has a marked boundary circle of length 2π with all its shorter arc distances preserved. A profile records one scalar for every point on that circle. The canonical example uses half the difference of the distances to opposite labels. Push the physical area measure to the space of profiles, retaining all sheets with positive weight.

**Theorem 14.1** identifies exactly the weak limits of those measures along area minimizing sequences of smooth orientable fillings, with unrestricted genus. The equivalent problem uses integer weighted plane charts and Stokes relations on finite lists of labels. Its minimum is the smooth infimum. Every minimizing area measure in the chart problem is recovered by smooth fillings. The limit itself need not be assumed smooth.

**Theorem 15.1** gives the sharp bound 2π if one such limit is invariant under rotations of the labels. This hypothesis only concerns the unsigned distribution of profiles. No symmetry of an individual surface is assumed.

**Theorem 16.1** applies even to sequences that need not minimize. For any sequence of nonround fillings of area at most 2π, after one fixed finite Fejér projection every weak limit of the unsigned area measures has a singular part of uniformly positive mass relative to its rotational average. Neither the cutoff nor the mass threshold is computed. Corollary 16.2 gives finite tests using area averages of polynomials of the Fourier coefficients. Corollary 16.3 shows that an infimum below 2π forces a nonseparable class of minimizing measures in total variation.

## Proof guide

- Sections 1–3 give a disk comparison with an error bound in terms of folds and small singular values. The quantitative disk stability theorem controls the mean square distance to the spherical profiles by a constant times the area excess to the power 2/5.
- Sections 4–8 vary the metric. Theorem 6.1 constructs one measure of short antipodal paths with a total variation bound for its directional second moment in the interior. Theorem 8.1 controls the area close to the tents.
- Sections 9–12 retain the starting label of each path in a monotone quantity across interior scales. Pairs of evaluations give bi-Lipschitz charts on countably many pieces up to null sets. The limiting path velocities determine the largest centered ellipse in each tangent unit ball.
- Theorem 13.1 proves equality of the limiting density and absolute oriented multiplicity. Lemma 13.2 replaces all the boundary loops of one cut simultaneously, paying for the absolute winding after their signed windings have been added. Section 14 builds the converse approximation by smooth surfaces. Corollary 14.3 proves uniqueness of the signs given a minimizing area measure.
- Sections 15–16 use the disk swept out by rotating a path of profiles to construct a one-form. Its exterior derivative controls area on two-planes containing the infinitesimal rotation. A weighted disk estimate excludes absolute continuity with respect to rotational averaging for the projected limits in Theorem 16.1.

The unrestricted orientable lower bound remains strictly above 6.224444164378. It remains open whether a minimizing sequence always admits an invariant limit. Simply averaging the measures can lose rectifiability and integer multiplicity. The proof has not been formalized in Lean.

## Reproduction

The ZIP contains main.tex and references.bib. Extract in an empty directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

In the complete release directory verify the files with

~~~sh
sha256sum --check SHA256SUMS
~~~
