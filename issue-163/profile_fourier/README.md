# Angular regularity and the filling area of the circle

**Theorem 1.1.** For the intrinsic circle of length 2π the infimum of the areas of compact connected orientable Riemannian isometric fillings is **strictly greater than 6.194185496389**, with no genus restriction.

[Read the paper](profile_fourier.pdf) · [TeX](profile_fourier.tex) · [Exact verifier](supplement/check_profile.py) · [Integer certificate](supplement/profile72.json.gz) · [Complete ZIP](../profile_fourier.zip)

This improves the [radial Fourier bound of 6.182433977151](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-7896700268) using the same 72 intervals and 76 odd frequencies. Section 5 uses the angular derivative of the distance profile to constrain all the higher cosine coefficients by a common positive measure. Section 7.2 shows directly why the original local test fails on the new data if one omits the correction. Theorem 8.1 concerns the limitations of the earlier method. The conjectural value 2π remains open.

The proof is computer-assisted. The repository's Lean formalization does not cover this result.

## Verify the bound

Run the following from the directory containing this README. Python 3.10 or newer with its standard library is sufficient.

~~~sh
cd supplement
python3 -B check_profile.py profile72.json.gz
python3 -B compare.py
~~~

The first command after changing directories checks all the finite hypotheses in the paper using integer and rational arithmetic. On the supplied file the output is

~~~text
Angular matrices 286 profile matrices 284
Floor of 10^18 times the action parameter 608112739075975796
Strict area bound in units of 10^-12 6194185496389
verified
~~~

The last command checks the comparison for the final interval in Section 7.2. The certificate and the reference verifier are also embedded in the PDF. In an empty directory with the PDF, Poppler can extract both with `pdfdetach -saveall profile_fourier.pdf`.

The SHA-256 digest of the decompressed JSON is `ecd0e6dd1c44c87de3913798cef0f096da113a396b6b74cde363511f833f644f`. The digest is for identifying the data. The proof uses the inequalities checked on their contents. From this directory, `sha256sum -c SHA256SUMS` verifies the packaged files.

## Alternative audit and numerical search

Run these optional commands in the supplement directory. The tested environment used Python 3.12.2, NumPy 2.4.4, SciPy 1.17.1 and python-flint 0.9.0.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B audit_profile.py profile72.json.gz
python3 -B search_profile.py trial
python3 -B check_profile.py trial.json.gz
~~~

The second verifier uses FLINT polynomial arithmetic and a different test for positive definiteness. Floating point suggests a square integer matrix P. The program verifies strictly positive diagonal dominance of P A Pᵀ by exact integer multiplication and comparison. This proves P is invertible and A is positive definite. The final rational comparison uses the bound on π from Section 7.

The default search command rebuilds a witness from the supplied numerical solutions in radial_grid.npz and profile_grid.npz. The following modes repeat progressively more of the optimization. Use a fresh output prefix for each run.

~~~sh
python3 -B search_profile.py --search joint
python3 -B check_profile.py joint.json.gz
python3 -B search_profile.py --restart all_stages
python3 -B check_profile.py all_stages.json.gz
~~~

The first mode repeats the joint profile and angular optimization starting at the radial solution. The second mode also recomputes that starting point. Floating-point searches can give different data and bounds on different systems. The proof uses the supplied certificate. No optimizer is needed for the reference verification.

## Build the manuscript

Keep the supplement directory next to the TeX source. With TeX Live, the amsart, newtx, fancyvrb and embedfile packages and the usual dependencies installed, run

~~~sh
latexmk -pdf -halt-on-error -interaction=nonstopmode profile_fourier.tex
~~~
