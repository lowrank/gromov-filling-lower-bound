# Degree one and the filling area of the circle

For the intrinsic circle of length 2π, the infimum of areas of compact connected orientable Riemannian isometric fillings in arbitrary genus is **strictly greater than 6.194335172737**. This bound is computer-assisted. The sharp area theorem below is analytic and has extra hypotheses. The full 2π conjecture remains open. These are research manuscripts without Lean formalizations.

[Download the complete archive](../degree_one.zip) · [Discussion on issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## What the four papers prove

| Paper | Result and scope |
| --- | --- |
| [Local filling minimality of spherical caps in arbitrary genus](caps.pdf) · [TeX](caps.tex) | Sharp local minimality and equality rigidity for every smooth convex disk in a fixed compact subset of the open hemisphere. A degree-one projection controls folds. Section 5 sums successive angular modes. Corollary 1.2 gives 2π with a fixed round collar and the interior proximity condition. |
| [Infinitesimal distance profiles on the round hemisphere](equator.pdf) · [TeX](equator.tex) | Theorem 1.1 identifies the kernel of the normalized linear equation. Theorem 4.2 gives a quadratic lower bound on the uniform correction required by angular Lipschitz continuity. The cost in area remains unknown. Theorem 4.3 concerns smooth one-sided deformations on a fixed marked disk. |
| [Two obstructions for Fourier bounds on filling area](scale.pdf) · [TeX](scale.tex) | A uniform gap below 2π for two specific classes of local tests, including the profile correction. For more general matrices satisfying the common action hypothesis there is a necessary condition on couplings between high frequencies at each small collar scale. These are limitations of proof methods. |
| [Angular moments and the radial action of circle fillings](radius.pdf) · [TeX](radius.tex) | Sharp angular moment constraints at fixed first coefficient and a geometric realization argument. Corollary 5.1 integrates an improved radial coefficient against the same certified data to obtain 6.194335172737. The realization argument is independent of that bound. |

The cap comparison requires all marked boundary distances to dominate their spherical counterparts. For each point in the filling there must also be some point in the comparison disk whose distances to the boundary dominate those in the filling up to a sufficiently small additive error. The second condition can be checked on a finite net. The tolerance is allowed to depend on the cap.

## Exact verification

The archive contains two sibling directories, degree_one and profile_fourier. Extract it into a fresh directory and keep both folders together. Run from the directory containing them with Python 3.10 or newer. The reference verification uses only the standard library.

~~~sh
python3 -B degree_one/verify.py
python3 -B degree_one/check_radius.py profile_fourier/supplement/profile72.json.gz
~~~

The [full verifier](verify.py) imports the [original checker](../profile_fourier/supplement/check_profile.py) and verifies all 286 angular and 284 profile matrices. It recomputes both actions by rational Simpson integration, exact here because the integrands on each subinterval have degree at most two. The comparison with π uses rational arctangent bounds. Expected output follows.

~~~text
Angular matrices 286 profile matrices 284
Floor of 10^18 times the original action 608112739075975796
Floor of 10^18 times the gain 14694441021414
Floor of 10^18 times the corrected action 608127433516997211
Strict area bound in units of 10^-12 6194335172737
verified
~~~

The [short check](check_radius.py), also embedded in the angular moments PDF, takes the original action floor and matrix inequalities from [Lemma 7.1 of the prior paper](../profile_fourier/profile_fourier.pdf). It verifies the increment by summing the endpoint formula. Adding separately rounded lower bounds gives 608127433516997210 at scale 10¹⁸, one unit less than flooring their sum. Both imply the same strict decimal bound.

The [original supplement](../profile_fourier/README.md) provides the data, optional numerical search and a second matrix audit based on integer congruences. Only the area bound in the angular moments paper needs the finite certificate. Run the checksum checks before rebuilding PDFs.

~~~sh
(cd degree_one && sha256sum -c SHA256SUMS)
(cd profile_fourier && sha256sum -c SHA256SUMS)
~~~

## Build the papers

Use TeX Live with amsart, newtx, microtype, embedfile and latexmk. Keep check_radius.py next to radius.tex.

~~~sh
cd degree_one
for paper in caps equator scale radius
do
    latexmk -pdf -halt-on-error -interaction=nonstopmode "$paper.tex"
done
~~~
