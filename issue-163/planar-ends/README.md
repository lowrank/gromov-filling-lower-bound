# The area excess of circle fillings with shrinking attachments

[Paper, 22 pages](planar-ends.pdf) · [Source ZIP](planar-ends-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Identity checks](anc/check.py) · [SHA256](SHA256SUMS)

Here A is an **infimum** in a prescribed conformal class of the antipodal quotient of a filling of the circle of length 2π. The same expansion holds for the infimum over closed metrics with every orientation-reversing loop of length at least π and for isometric fillings with the indicated cut. The boundary parametrization can adjust while preserving antipodes.

**Theorems 1.1 and 1.2** give the first area correction at fixed centers. Remove disks of stereographic radii r and sew in compact orientable bordered Riemann surfaces along their analytic collars. Each site contributes 4r²Θ to the excess above 2π, up to an error of smaller order than the sum of squared radii. The constant Θ is a variational minimum on the surface with one planar end. It is zero in genus zero. In positive genus it strictly exceeds the Bergman kernel contribution plus the integral of a directional variance.

**Theorem 1.3 and Corollary 9.3** allow the centers to approach each other. The number of sites is fixed. Disks at separations large compared with their radii contribute additively. For disks shrinking to one point in a common chart there is a joint planar minimum, even for arbitrarily small gaps. The error estimate is absolute on the scale of the sum of squared radii and permits varying attached surfaces. For fixed pieces of positive genus the excess is bounded above and below by positive constants times this sum. Figure 1 shows the alternatives for two tori.

**Corollary 10.1** treats six clustered simple branch values of a cubic cover with a three-cycle around the complementary band. The genus-two area excess has leading term 4Θ tan(ε/2)^(2/3), with positive coefficient. The infimum using only odd line lifts of the original projection tends to 2π/3.

These results concern shrinking regions. The hemisphere bound for unrestricted genus two remains open.

## Reading the proof

1. Equations (1.6) and (1.7) define the planar minimum. Proposition 2.1 writes it as a pole contribution plus nonnegative energy. A weighted distance identity gives the lower bound in Section 3.
2. Section 4 recovers the angular part of the density at infinity from a Fourier identity and obtains the sign needed to interpolate the functions. Section 5 extends it by transport on the sphere and inversion of great-circle averages.
3. Section 6 constructs fillings with the required boundary distances. Section 7 approximates the coefficient from below on bounded regions and proves convergence of densities.
4. Section 8 proves that the approximation is uniform over the attached pieces by taking limits on the exterior annulus alone. Section 9 gives the composition rule for groups of disks and shows how to pass to limiting configurations. Sections 10 and 11 give examples.

## Reproduction

After extracting the source ZIP, build the PDF with a TeX installation including BibTeX, newtx and TikZ.

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

The optional checks use Python 3 and SymPy, tested with Python 3.12.2 and SymPy 1.13.3. In an environment with SymPy installed run

~~~sh
python anc/check.py
~~~

The script checks energy identities, a cutoff estimate, the projection and flux formulas, changes of coordinates, 32 angular modes and Legendre factors, cubic monodromy, and the annular competitors. It does not evaluate the variational minimum. The analytic arguments are written proofs and have not been formalized in Lean.

From the published directory, verify the files with

~~~sh
sha256sum --check SHA256SUMS
~~~
