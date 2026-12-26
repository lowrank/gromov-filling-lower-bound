# Shortest path cycles and return times in circle fillings

[Three papers, TeX and programs](../rays.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Previous signed comparison](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8096501405)

The unrestricted orientable lower bound remains [A > 6.224408145006](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8095501477) for the intrinsic circle of length 2π. The three manuscripts explain which local errors can cancel and give a sharp stability exponent on rotational disks. The comparison with 2π in arbitrary genus remains open.

## What can cause a deficit?

[Cycle areas and a correction on Fourier levels](cycles.pdf) · [TeX](cycles.tex) · [Checker](check_cycles.py)

Order the distinct initial directions of shortest paths from a point to a finite boundary mesh in two ways, first by the targets and then by angle at the point. Compose boundary succession with inverse angular succession. The cycles of this permutation control how much signed area the first polygon can gain over the convex hull of the directions.

- Every transposition contributes at most zero. Only cycles of length at least three can give a positive contribution. A sufficient criterion for the sharp area inequality allows reversed triples, provided the cycle cost vanishes in the limit almost everywhere.
- The genus-dependent upper bound for excess drops from 2g to 4g/3, with a further saving unless 3 divides g. The coefficient 4/3 is sharp for the finite order model. If A ≤ 6.22441 then g times the area where the limiting cost is positive exceeds 0.13848. Directions missing from the convex hull impose an additional cost.
- Theorem 4.2 relates the signed Fourier error on any annulus to the shortest path polygon excess. It keeps a term calculated on the two level traces and the area omitted at critical points. The trace terms telescope. Corollary 5.1 compares the resulting inequality with a known area form.

[Angular jumps and the cut time of a boundary ray](jumps.pdf) · [TeX](jumps.tex)

As a target moves along the boundary, the initial direction of its shortest path from x can jump. At a jump the two limiting paths give an interval of tangential momenta at the boundary. Theorem 1.1 counts these jumps at a fixed target, distance and momentum. The count uses their signs and equals the difference between two interval indicators, ending at π and at the cut time of the corresponding ray.

Theorem 1.2 restricts this count to distances above the first return time and below π. It expresses the area deficit as a weighted integral of the jumps, less the excess of long returns and the volume of trapped directions, all in the same normalization. Section 7 checks the signs on a cylindrical collar, gives examples of positive jumps with zero weight, and relates the formula to the explicit disks in the third paper.

## How large can cancellation be?

[Sharp stability of return times on a rotational filling disk](stability.pdf) · [TeX](stability.tex) · [Checker](check_stability.py)

On a rotational isometric disk let S be the area minus 2π. Integrate the amounts by which the first return time falls below π and exceeds π over absolute incoming tangential momentum from zero to one. For 0 ≤ S ≤ 1 these two integrals are bounded by 5 and 3 times the cube root of S, respectively. The trapped volume divided by 4π is also at most 3 times the cube root of S.

The exponent is sharp. Proposition 4.2 constructs smooth disks with decreasing circle radii, zero trapped volume and S = 1/(8n^(3/2)). Both return integrals divided by the cube root of S converge to 1/16. Section 5 treats sharpness of the trapped-volume estimate with nonmonotone radii.

Corollary 6.3 gives a cubic remainder in the 160-mode comparison with 6.241791815380. The return discrepancies in that corollary are measured on auxiliary disks. The left side still includes the variation of the discrepancy of gradient determinants. Neither a strictly positive uniform remainder nor the upper bound on the error needed to improve the unrestricted estimate is proved here.

## Verification

From the extracted rays folder, use Python 3.10 or later with its standard library.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_cycles.py
python3 -B check_stability.py
~~~

The first program tests the two triangle identities on all 46,232 cyclic orders of sizes three through nine using a rational circle configuration at each size. Of these orders 469 have only fixed points and transpositions in the discrepancy. The analytic proof works for all sizes and all angular locations. The second program checks rational upper bounds for the constants, the positivity estimate in the inversion, and selected sums over half-periods. The corresponding Python sources are embedded in the first and third PDFs. The geometric arguments are analytic research proofs without Lean formalizations.

Run [make_pdfs.sh](make_pdfs.sh) in this directory to rebuild the three papers and compare the embedded programs byte for byte. This requires TeX with the New TX fonts, TikZ, latexmk and pdfdetach. Check the distributed hashes before rebuilding because PDF timestamps can change.
