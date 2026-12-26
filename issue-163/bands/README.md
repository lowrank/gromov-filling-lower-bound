# More Fourier terms and their limits

This is a research supplement to [issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163). It concerns orientable Riemannian fillings of arbitrary genus. The [unrestricted bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains strictly above 6.224440020976. Sharpness for the whole hemisphere without additional hypotheses is open. None of the papers is a Lean formalization.

## Sharp comparison and obstructions

[Minimal fillings of spherical disks up to latitude arcsin(8/25)](latitude.pdf) gives a self-contained proof for any smoothly bounded closed topological disk in the unit sphere with z ≥ 8/25. Boundary distances must dominate the ambient spherical distances. Equality forces the filling to be isometric to the disk with its intrinsic distance. An isometric filling of the intrinsic circle of length 2π has area at least 2π if it contains a standard round boundary collar of width arcsin(8/25).

The proof uses three circular averages and seven nonzero squared integrals. Section 7 separates this gain from reweighting the [earlier five forms](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8102304061). Two short lists of test vectors rule out the first three integrals on either the old or new list of radii. This comparison uses the two Hardy space tests with a uniform third harmonic allowance of at least 2/9. We do not claim that seven integrals are necessary.

[Differential identities and limits of the Fourier comparison](limits.pdf) derives equations for the matrix entries at different heights. The obstruction applies for any number of circular averages and integrals with fixed coefficients. Theorem 6.1 also treats closed two-forms built from the residual differentials, including couplings that vary with position and the residual. It states the precise regularity and local testing assumptions. The area bound itself has no such restriction.

| Required comparison | Necessary minimum height | Angular radius must be below |
| --- | --- | --- |
| Two Hardy inequalities with allowance at least 2/9 | z* > 19/61 | arccos(19/61) |
| Single inequality and upper bound on the subspace of zero constant term | z* > 2/7 | arccos(2/7) |
| Direct area inequality for all smooth local profiles with the spatial gradient bound | z* > 1/9 | arccos(1/9) |

The second row applies to the two inequalities for any positive allowance, even one that varies with height. The last row tests all admissible local data near spherical profiles. An argument exploiting the canonical profiles of a filling or a signed integral over a level could behave differently.

## Beyond the pointwise tests

* [Rigidity of radial coefficients](fixed.pdf) uses the first variation to analyze the extra derivatives produced by varying radii and coefficients. Within the stated class of radial corrections the weights must be constant after averaging. A term involving the longitude differential permits varying coefficients inside the certified cap. The area excess also controls the mean squared profile error and its spatial derivative there.
* [Propagation of area deficits across spherical levels](propagation.pdf) applies to unrestricted orientable circle fillings. The sign is that of the [corrected Theorem 9.1](https://github.com/lowrank/gromov-filling-lower-bound/blob/5b364d42ddae2efaa4c2390c082038667bc4b8b7/issue-163/disk/hardy.pdf). A positive inner cap deficit forces Fourier energy in the adjacent shell. The proof allows singular parts of the height distribution.
* [The normal trace and signed area](seam.pdf) studies the paired linear transport model on two half-planes. A nonzero normal trace can have positive third harmonic energy and zero total quadratic area cost. The paper computes the signed term at a fixed height and gives an estimate for imperfect pairing. Realization by a nonlinear filling and control of the pairing error remain open.

## Verification

Run these commands in the extracted directory with Python 3.12. The first two programs use only the standard library. The interval checks use python-flint 0.9.0. The last program starts four worker processes.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_limits.py
python3 -B check_propagation.py
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python -B check_terms.py
.venv/bin/python -B check_latitude.py
~~~

| Program | Inputs and proof obligation |
| --- | --- |
| check_limits.py | Reads pair.json, hardy.json and jet.json. Checks three exact polynomial certificates with integer vectors, rational interpolation and explicit bounds on all remainders. Floating output is for display. |
| check_propagation.py | Checks the five rows of the cap estimates and the rational reserve and wedge bounds in the level argument. |
| check_terms.py | Reads old.json and new.json. Uses ball arithmetic to solve for positive weights certifying infeasibility for each short list of forms. |
| check_latitude.py | Checks 7,200 angular intervals and 3,457 pairs of finite matrices, with a Schur complement for the second matrix. Checks the rational inequalities for series tails and interpolation. See Section 6 of latitude.pdf for the analytic estimates. |

No optimization software is needed. The proof data and verifiers are also embedded in the PDFs that use them. The TeX files have the same base names as the PDFs. Compile from this directory with latexmk, for example by running the following commands in a copy.

~~~sh
mkdir -p build
for f in latitude limits fixed propagation seam
do
    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build "$f.tex"
done
~~~
