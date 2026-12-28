# A Bergman kernel criterion for the filling area of the circle

[Paper](bergman.pdf) · [Source ZIP](bergman-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

The boundary is a circle of length 2π with its shorter arc distance. The filling is a compact connected orientable Riemannian surface and may have any genus.

**Theorem 1.1** gives the sharp bound with rigidity if the normalized Bergman kernel of the capped surface is sufficiently small at one point of a fixed compact subdisk of the cap. The threshold depends only on the subdisk. Its value is unknown.

**Theorem 1.2** identifies the corresponding limit. For a sequence with area having limit superior at most 2π, vanishing of the kernel at one such point is equivalent to convergence of the first harmonic energy to π. Either implies that the area tends to 2π.

**Equation (1.3)** excludes a nonround filling of area at most 2π whenever the center value is at least (π² − 7ζ(3) − 8/(350π))/(16 + π² − 7ζ(3) − 8/(350π)), approximately 0.08298579770. Page 5 gives a worked example on a punctured square torus.

**Theorem 2.3** proves an explicit loss in the first harmonic energy estimate. Write d for the excess of the joint harmonic energy above π. For d ≤ 0.572, the quantity π²A/16 − 7πζ(3)/8 − d exceeds 1/350. This applies whenever A ≤ 2π. The proof couples each odd frequency j to j + 2. Proposition 2.2 gives a separate estimate with all the odd Taylor coefficients of holomorphic forms.

## How the proof works

* Section 2 constructs a complex harmonic function with one simple pole. Its antiholomorphic energy is π times the normalized kernel at the pole. The area formula bounds the average number of extra preimages.
* In Section 2.4, the second Fourier coefficient of the squared gradient measures the interaction between odd frequencies two apart. Multiplying the harmonic extension at frequency j by the square of the first harmonic extension gives the boundary trace at j + 2. Stokes then provides the mixed boundary integrals.
* Sections 3–5 transfer the distance profiles to a planar domain by signed sums over preimages. Pu's inequality on doubled disks determines the limiting profiles. Equality in the gradient bound for one label excludes area concentration on exceptional preimages.
* Section 6 independently reduces the coefficient of the harmonic energy excess in the area inequality from 4 to 1788/511. Corollary 6.4 gives an additional estimate with the fifth power of the local comparison radius.
* Appendices A–H give the local area comparison, rigidity and the distribution estimate used in the proof.

The intermediate range of the kernel remains open. The [unconditional area proof](../hexagon/orientable.pdf) still gives A > 6.224440020976. The [previous harmonic energy paper](../energy/energy.pdf) relates this energy to signed Fourier volumes and intrinsic distances.

## Reproduction

The standalone ZIP contains only main.tex and references.bib. Extract both files to one directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

To check the distributed files, run the following command in this directory.

~~~sh
sha256sum --check SHA256SUMS
~~~

The proof is analytic. It has not been formalized in Lean.
