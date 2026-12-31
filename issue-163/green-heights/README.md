# Green functions and random pairs of arcs for circle fillings

[Paper, 32 pages](green-heights.pdf) · [Source ZIP](green-heights-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Exact checks](anc/check.py) · [Checksums](SHA256SUMS)

Identify boundary antipodes of an orientable isometric filling of the intrinsic circle of circumference 2π. The genus g refers to the filling. The closed quotient N has Euler characteristic 1 − 2g. Let P(N) be the infimum of areas within its conformal class when every orientation-reversing loop has length at least π. The area of the filling is at least P(N).

## Results

- **Theorem 1.1** uses two great arcs meeting at the same random point on a hemisphere. Its vertical projection is uniform on the disk. The resulting mean arclength is isotropic, and the spread in total path length gives a positive term measured by the angular discrepancy C. For the largest positive critical height T of the odd Green function, the bound is P(N) ≥ 2π / [1 + (4T − c C)/π²], where c = (32/(9π))².
- **Theorems 1.2 and 1.3** give a pole with at most 2g − 2 positive saddles, counted with multiplicity. Almost every class needs at least 2g − 2 distinct positive heights. This yields another proof of the genus-one comparison. In genus two the loci admitting zero, at most one and at most two distinct positive heights have dimensions 7, 8 and 9. The same dimensions occur under strict area comparison.
- **Theorem 1.4 and Proposition 5.2** give further tests using changes of conformal structure, short angular intervals and passage across a slit.
- **Theorem 1.5** reduces the genus-two closed infimum to 1,323 families up to dihedral relabeling. A family has seven free equatorial lengths and two slit heights. The count is for presentations, which can describe the same surface. For equal intervals, Proposition 11.3 gives the exact minimum C = (2 − √2)/8. The strict comparison holds for either choice of opposite endpoints in each selected orbit when both heights are at most 23/1000.
- **Theorem 1.6** proves that if P(N) ≤ 2π in genus two, the maximum Green height at every pole is below 230 and every conformal cylinder with noncontractible core has modulus below 72. Consequently every simple two-sided closed hyperbolic geodesic has length greater than π/73. Modulus means height divided by circumference. The proof includes the area estimate for separate orientable attachments.

The comparison for intermediate heights remains open. The paper gives no new genus-independent numerical lower bound.

## Reproduction

Extract the ZIP and run the following commands from its root.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The ZIP contains the TeX, bibliography and Python script. The script uses only the standard library. It checks the small genus-one words, all 2,027,025 labeled genus-two pairings, the choice of slit pairs, the orbit counts, the equal-length minimizer and rational bounds used in the estimates. The analytic proof is in the paper. There is no Lean formalization.

With the complete publication directory, verify file integrity by running `sha256sum --check SHA256SUMS`.
