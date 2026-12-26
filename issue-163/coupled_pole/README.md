# A pole term and coupled Fourier moments for circle fillings

For the intrinsic circle of length 2π, the infimum of areas of compact connected orientable Riemannian isometric fillings is **strictly greater than 6.224080170559**, in every genus. The gap to 2π is about 0.059105. The proof is computer-assisted. This result is outside the repository's Lean formalization.

[Full proof](coupled_pole.pdf) · [TeX](coupled_pole.tex) · [Probability and Fourier positions](positions.pdf) · [Complete ZIP](../coupled_pole.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

| Construction | Strict lower bound | Source |
|---|---:|---|
| 128 modes and scalar profile cap | 6.196405027085 | [PR 164](https://github.com/lowrank/gromov-filling-lower-bound/pull/164) |
| 38 modes and infinite pole sum | 6.214082630176 | [Small certificate](supplement/pole38.json.gz) |
| 160 modes and infinite pole sum | 6.223868378379 | [Base certificate](supplement/pole160.json.gz) |
| Same base data with coupled endpoint tests | **6.224080170559** | [Two columns per interval](supplement/shifts.json.gz) |

The pole sum uses the mixed radial coefficients c(r)/j at **all** odd frequencies. Fejér averaging gives a square wave and one additional bounded covector. The boundary integral contributed by this family is 4πc(1). Its angular test introduces a point mass and weights of the form A + |sin u| E.

The second step uses the same Fourier moments at the two ends of each interval. The difference between separate and shared minimization is a nonnegative variance with an exact decomposition under successive averages. Two columns computed at the midpoint reduce the whole interval to a cubic matrix of order two. Bernstein coefficients certify the two halves without further large matrix tests. The earlier shared-moment argument and the scalar verification in PR 164 motivated this step. The new computation starts from the pole data and does not import either earlier numerical bound.

## Reproduce the proof

Python 3.10 or later and the standard library suffice. From the directory containing this README run

~~~sh
cd supplement
python3 -B check_joint.py pole160.json.gz shifts.json.gz 5
~~~

The final argument is the optional number of workers. The verifier checks the input arrays, all 288 reciprocal-weight tests and 288 matrices with 322 positive pivots each. It computes 144 pairs of cubic bounds, integrates them exactly and compares the resulting rational expression using bounds on π. It takes several minutes. Expected output follows.

~~~text
Intervals 144
Endpoint matrices 288
Base bound in units of 10^-12 6223868378379
Floor of 10^24 times the action increment 20792648671840289374
Strict area bound in units of 10^-12 6224080170559
verified
~~~

The four required files are embedded in the main PDF. In an empty directory containing that PDF, run the following.

~~~sh
pdfdetach -saveall coupled_pole.pdf
python3 -B check_joint.py pole160.json.gz shifts.json.gz 5
~~~

Optional checks from the supplement directory follow.

~~~sh
python3 -B test_joint.py
python3 -B check_pole.py pole38.json.gz 2
python3 -B check_pole.py pole160.json.gz 4
~~~

The two base checks give 6214082630176 and 6223868378379 in units of 10⁻¹². They use the base endpoint matrices without the extra columns. From the directory containing this README, use the command below to check the packaged files.

~~~sh
sha256sum -c SHA256SUMS
~~~

## Probability and positions

The [companion paper](positions.pdf) and its [source](positions.tex) give an exact probability representation for every odd Fourier position of an antiperiodic 1-Lipschitz profile. The same distribution generates all the moments. If its density and centering constraints are dropped, the allowed positions form the convex hull of a one-angle curve. Writing ε = 1 − |W₁|, the sharp leading error through a fixed largest odd frequency N is (N² − 1)ε²/12 in the maximum norm. For growing initial segments the error is o(ε) exactly when N√ε tends to zero. The paper also gives the exact joint constraint on positions 3 and 5.

The last section of the companion paper reports a floating-point experiment. **It contributes no increment to the proved area bound.** From the supplement directory with NumPy and SciPy installed, reproduce the four objectives and compare the joint and independent positions as follows.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cd positions
export PYTHONPATH=..
python3 -B independent.py base36f.npz gon36_12.npz gon36_32.npz joint36.npz
python3 -B interact.py joint36.npz
~~~

To repeat the joint search, use a fresh output prefix.

~~~sh
python3 -B joint.py base36f.npz trial --jobs 1 --gon 12 --mu0 5e-5 --mu1 3e-7 --blend 0.997 --shrink 0.37 --inner 30 --first 40
python3 -B independent.py trial.npz
~~~

A second test with 72 intervals and 20 modes gave 6.208433830 after the iteration limit. This came in below the saved third-only score of 6.208832479. The commands below check the saved data, then show the two stages of the exploratory search. The optimizer uses multiprocessing with the fork start method on Linux. Its iterates can vary with the numerical libraries.

~~~sh
python3 -B independent.py base72f.npz bl72_0.999.npz p72_adj.npz
python3 -B interact.py p72_adj.npz
python3 -B joint.py base72f.npz trial72 --jobs 2 --gon 12 --mu0 1.5e-5 --mu1 1.5e-5 --blend 0.9997 --first 45
python3 -B joint.py trial72.npz polished --adaptive --jobs 2 --gon 12 --mu0 3e-5 --mu1 3e-5 --first 20
python3 -B adjust72.py polished_best.npz adjusted.npz
~~~

## Optional discovery and audit

Run these in the supplement directory. The optimizer and the quadrature audit require NumPy and SciPy. The audit checks the pole data before the coupling correction. The search for the extra columns uses the upper Gram matrices of the base data. The verifier accepts any proposed columns that pass its checks.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B audit_pole.py pole160.json.gz
python3 -B make_shifts.py pole160.json.gz trial_shifts.json.gz
python3 -B check_joint.py pole160.json.gz trial_shifts.json.gz 5
~~~

The supplied floating-point solution can be exported to a fresh base certificate.

~~~sh
python3 -B export_pole.py pole160.npz rebuilt
python3 -B check_pole.py rebuilt.json.gz 4
~~~

The original search parameters for the base data follow. A search of this size can take hours. Floating-point results may vary across systems.

~~~sh
python3 -B search_pole.py 144 160 --power 2.4 --groups 0:640:-1,47:640:-1,94:640:-1,141:640:-1,188:960:-1,213:960:-1,238:960:-1,263:960:-1 --smooth --mu1 1e-7 --out big
python3 -B polish_pole.py big.npz big_p
~~~

## Rebuild the papers

From the directory containing this README, with TeX Live and the newtx and embedfile packages, run

~~~sh
latexmk -pdf -halt-on-error -interaction=nonstopmode coupled_pole.tex positions.tex
~~~
