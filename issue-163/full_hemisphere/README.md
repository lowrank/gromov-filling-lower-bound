# Local filling minimality of the round hemisphere in arbitrary genus

[Main paper](hemisphere.pdf) · [TeX](hemisphere.tex) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The intrinsic circle has length 2π. The competitors are compact connected orientable Riemannian surfaces of any genus with the given boundary distances. Theorem 1.1 proves the sharp lower bound **2π**, with equality only for a round hemisphere, in a uniform neighborhood defined using antipodal boundary distance profiles. There is **no fixed collar**. The radius is existential. The result gives no new numerical bound for unrestricted competitors.

## What the local theorem covers

- Theorem 1.2 gives a comparison for closed surfaces with an isometric involution displacing every point by at least π. The initial comparison with the sphere must be equivariant, have degree one and increase distances by at most a small additive error.
- Theorem 8.1 bounds the area outside every smaller profile neighborhood in a hypothetical counterexample. Corollary 8.2 only requires the initial distance comparison on a sufficiently large subset containing the marked boundary.
- Section 9 gives a test directly on the sine of half the antipodal boundary distance difference. Round profiles have only the first harmonic. Corollary 9.2 forces a fixed positive amount of higher Fourier energy on every nonround filling of area at most 2π. The threshold depends on the unknown neighborhood radius.

The main argument doubles the filling and uses all points of the sphere as distance labels. A fixed point chooses a projection and lifts of those labels. Integer multiplicity and the degree-one condition are used to recover individual profiles from signed fiber sums. The proof does not apply to rational chains.

## Angular subdivision

[Angular refinements and the filling area of the circle](refinement.pdf) · [TeX](refinement.tex) · [Exact finite tests](check_refinement.py)

Theorem 1.1 splits the area on any dyadic grid into 2π log 2 and an integral including the spatial gradients of the differences between successive projections. Theorem 5.1 gives a necessary lower bound for this part of the integral on any one sufficiently fine grid in a hypothetical counterexample. The required depth depends on the local neighborhood radius. The sharp lower bound for the entire integral remains open.

Theorems 2.1, 3.1 and 4.1 give a fixed subdivision test for distance to the hemisphere, a weighted variance decomposition of the deficit in Züst’s total pair weight, and logarithmic stability with sharp order.

## Two companion papers

- [The exact angular obstruction at the equator](angular.pdf) · [TeX](angular.tex). A determinant over triples of projective points gives the quadratic correction needed for angular Lipschitz continuity. Nested trigonometric interpolation expresses the length variation as a sum over all inserted points.
- [Cubic area excess for circle fillings near a bent equator](cubic.pdf) · [TeX](cubic.tex). Smooth disks realize the infinitesimal profiles with quadratic error and cubic area excess. This excludes a general lower bound by a positive constant times the profile distance to any power below three. The matching cubic lower bound is for the fixed longitude marking and the restricted metric and support conditions in equation (1.2).

These papers use the notation of [Infinitesimal distance profiles on the round hemisphere](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/da29854ae233b4cde673f100f0700e9ac369c578/issue-163/degree_one/equator.pdf).

## Verification

The four proofs are analytic research manuscripts. They have no Lean formalization. The optional [Python script](check_constants.py) uses exact fractions to check the scalar trigonometric bounds in Section 4 of the angular paper and the two layer integration constants in the main paper. The second script checks the alternating grid identities with exact polynomial arithmetic through 64 labels and tests the weighted variance identity on rational directions. Neither script checks the geometric proofs or computes the neighborhood radius.

From this directory, run the checks before rebuilding the PDFs. Rebuilding requires latexmk and a TeX installation with the packages in the preambles, including newtx.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_constants.py
python3 -B check_refinement.py
latexmk -pdf -halt-on-error -outdir=build hemisphere.tex angular.tex cubic.tex refinement.tex
~~~

The unrestricted orientable lower bound in the [previous issue update](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-7897769083) remains **strictly greater than 6.194335172737**. Its proof and exact verification code are in the [separate certificate bundle](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/da29854ae233b4cde673f100f0700e9ac369c578/issue-163/degree_one.zip).
