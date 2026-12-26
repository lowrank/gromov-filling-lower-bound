# Minimal fillings in a spherical cap of height two thirds

[Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163) · [Main paper](hardy.pdf) · [TeX](hardy.tex) · [Verifier](check_hardy.py) · [Download everything](../disk.zip)

Let Ω be any smoothly bounded closed topological disk on the unit sphere contained in z ≥ 1/3. Let M be a compact connected orientable Riemannian surface of arbitrary genus, with a homeomorphism of its boundary to the boundary of Ω. If marked distances in M dominate the corresponding spherical distances, then M has area at least the area of Ω. Equality forces an isometry extending the marking, using the intrinsic metric of Ω.

For the cap itself this gives **4π/3** with the *spherical* boundary distances. For the intrinsic circle of circumference 2π it gives **2π** when the filling contains a standard round boundary collar of width arcsin(1/3), about 19.47 degrees. The [earlier local result](../degree_one/caps.pdf) required an additional proximity hypothesis. Here the rest of the filling need only satisfy the boundary distance inequalities.

The [unrestricted orientable estimate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains **A > 6.224440020976**. These are research manuscripts and have no Lean formalization.

## What the comparison measures

The spherical projection sets the first Fourier coefficient of the profile error to zero in the moving angle of the spherical gradients. The spatial derivative of each higher coefficient involves both neighbors. Evaluating the whole series at a moving point of the complex disk cancels these couplings. A zero at the moving square-root branch point lets one integrate up to it and still differentiate without an endpoint correction. Each resulting Jacobian integrates to zero because the error vanishes on the marked boundary.

* [The main paper](hardy.pdf) uses two circles and three integrals to that branch point. The change of variables in Section 6 is unitary in the Hardy space. It keeps the geometric rate in the tail estimates fixed as the latitude changes. Inequality (5.5) also controls the energy of the third harmonic by the excess area.
* [The shorter proof](cap.pdf) · [TeX](cap.tex) · [Checks](check_cap.py) uses just one circle. It reaches angular radius π/3 by elementary inequalities with a five-row table of rational comparisons.
* [Signed passages](passages.pdf) · [TeX](passages.tex) · [Checks](check_passages.py) derives a two-momentum identity on any orientable filling, without selecting a continuously varying maximizing interval. Section 6 shows why the height cutoff may need to depend on momentum when there are multiple moving maxima.
* [Four blocks of minimizing directions](blocks.pdf) · [TeX](blocks.tex) · [Checks](check_blocks.py) proves the sharp estimate and equality rigidity under a cyclic-order hypothesis. It implies the genus-one bound. A five-block example defeats the pointwise polygon tests. The example concerns angular data alone.

## What prevents passage to the equator

Theorems 7.1 and 8.1 of the main paper are analytic. For any common signed measure of radii and any fixed finite list of the squared integrals used there, a differential identity for the first two modes forces a radial spectral inequality. The two Hardy space tests must fail by the time the target reaches z = 1/39. Even imposing the exact pointwise spatial gradient bound cannot carry the indicated pointwise inequality down to z = 1/4095. These are upper limits for a particular proof strategy. Neither value is claimed optimal.

If one allows coefficients varying with latitude, the necessary concentration estimate in Theorem 8.1 still applies. Stokes would also require the derivatives of such coefficients to be accounted for. Theorem 9.1 gives a signed estimate for every filling using the area of an outer belt and an integral on its inner boundary. The corrected version subtracts the signed integral with the level oriented as the boundary of the inner cap. The first posting had the opposite sign in (9.1) and (9.2). Controlling the difference is open.

## Verification

The proof for z ≥ 1/3 is computer-assisted. The angular estimate uses 7,100 intervals. The real ball computation checks two symmetric matrices of orders 28 and 56 at 569 nodes. Section 6 gives explicit operator norm estimates for omitted Fourier modes, series tails and interpolation. No optimization solver or saved floating-point solution is needed to check the inequalities. The other three scripts use standard-library arithmetic for auxiliary checks.

Run from this directory. The replay was tested with Python 3.12 and python-flint 0.9.0. The main calculation takes about a minute on one CPU in the test environment.

~~~sh
sha256sum --check SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python -B check_hardy.py
.venv/bin/python -B check_cap.py
.venv/bin/python -B check_blocks.py
.venv/bin/python -B check_passages.py
~~~

For each paper the corresponding Python file is also embedded in its PDF. To rebuild all four papers and compare the extracted files, use TeX Live with amsart, newtx, microtype, hyperref, embedfile, latexmk and Poppler's pdfdetach.

~~~sh
bash make_pdfs.sh
~~~
