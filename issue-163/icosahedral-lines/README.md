# Intersections of lifted projective lines and circle fillings of genus two

[Paper, 17 pages](icosahedral-lines.pdf) · [Source ZIP](icosahedral-lines-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checks](anc/check.py) · [SHA256](SHA256SUMS)

For a genus-two orientable filling of the intrinsic circle of length 2π, identify antipodes on the boundary. Write X for the orientation double of this closed nonorientable quotient. The area of the filling equals the area of the quotient. The double has twice that area.

**Theorem 1.1 and Corollary 1.2.** Suppose X admits a holomorphic degree-three map to the sphere intertwining the deck involution with the antipodal map, simply branched at the twelve vertices of a regular icosahedron. Then the filling area exceeds **15/2**. The result covers all 242 connected sheet assignments over a fixed labelled branch set, up to relabelling the three sheets. The area exceeds **120/19** when each branch value lies within five degrees of its prescribed vertex. More generally a quasiconformal marking of the quotient with distortion K from a reference cover gives area above **15/(2K)**.

**Theorem 1.3.** A real family of smooth canonical curves of genus four with exchanged cubic pencils satisfies the hemisphere bound for all parameters from zero through 1/432. At positive parameters neither cubic pencil descends. The proof transports the estimate from the central quadric cone by the Teichmüller metric.

**Propositions 8.1 and 8.2.** On a different family with clustered branch points, the infimum using every odd lifted-line constraint for a single projection tends to 2π/3. The infimum over actual isometric fillings in the same conformal classes tends to 2π. The factor of three measures the loss in that relaxation.

## Reading the proof

1. Proposition 2.1 gives the weighted area inequality. The mod-two intersection of lifts of degree one determines their overlap because two projective lines meet exactly once.
2. Lemmas 3.2 and 3.3 control the variance of the Funk transform and the amount subtracted for disjoint pairs.
3. Proposition 4.1 computes the possible disjoint pairs in a slit chart. Figure 1 shows the triangular case with 21 such pairs. Section 5 combines the estimates.
4. Sections 6 and 7 handle the change of rulings and construct an equivariant cubic branched projection with an explicit distortion factor on any nonhyperelliptic double of genus four.
5. Section 8 compares the two infima for clustered branching. Reparametrizing the unbranched band changes the family of test curves.

## Verification

From the extracted archive run the following commands with a TeX installation including BibTeX, newtx and TikZ, and Python 3 with its standard library.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

From this directory the published files can also be verified with the following command.

~~~sh
sha256sum --check SHA256SUMS
~~~

The checker uses integer and rational arithmetic. It reconstructs the slit words and intersection positions in the quadratic field, enumerates the two sets of 121 representatives, checks the figure's disjoint pairs and all rows of Table 1, bounds the constants, and verifies the resultant by interpolation at thirteen integers. The geometric and analytic arguments are written proofs. No Lean formalization is claimed.

These are results for specified conformal classes. The hemisphere bound in unrestricted genus two remains open.
