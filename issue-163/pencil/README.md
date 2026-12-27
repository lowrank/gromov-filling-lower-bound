# Circle fillings and crossing angles

[Complete archive](../pencil.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

## Orientable fillings in arbitrary genus

[Journal-style proof](orientable.pdf) · [TeX source](orientable.tex) · [Second integration and worked example](trace.py) · [Original input files](https://github.com/lowrank/gromov-filling-lower-bound/tree/6ffeccc75c2788159a53114a648837d31ad82292/issue-163/pattern/supplement)

**The infimum of the area is strictly greater than 6.224440020976.** The boundary is the intrinsic circle of circumference 2π, isometrically embedded for the path distance in the surface. The hemisphere gives the upper bound 2π. This is an expanded proof of the [previous result](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845). It uses exactly the same verifier and inputs. It is independent of the closed problem.

* Section 2 computes the round profile, proves the first estimate from Stokes' theorem and bounds the position of the rotated third Fourier coefficient.
* Sections 3–5 construct a form from vanishing holomorphic moments, justify its boundary integral, and compare its density with a quadratic form.
* Sections 6–8 prove the angular and radial estimates and reduce the uniform area bound to finite integer inequalities. The cubic controls of the radial correction are recomputed from the other inputs.
* Section 9 explains a limitation of using only holomorphic moments. Appendix A works out a full coefficient, then integrates both recorded actions by exact quadrature different from that in the verifier.

The proof uses the finite certificate embedded as **verifier.zip** in the PDF. Its SHA-256 is **0b2d325453fb0f4a5e1850a364738ba953711e25aa2b409e232177b089ecbe57**. The PDF also carries a copy of **trace.py**. With Poppler, unzip and Python 3.10 or later, run the following from this directory after unpacking the archive.

~~~sh
sha256sum -c SHA256SUMS
mkdir -p replay
cd replay
pdfdetach -saveall ../orientable.pdf
cmp trace.py ../trace.py
unzip -oq verifier.zip
python3 -B trace.py supplement --cell
(cd supplement && python3 -B check_harmonic.py 4)
cd ..
~~~

The first Python command checks the actions and one coefficient. Omit the final flag for the quick integration only. The second Python command checks all 288 endpoint matrices and both sets of cubic controls. The argument 4 is a worker count. Both programs use only the standard library. The last lines of the full replay are

~~~text
frozen strict lower bound in units of 10^-12 6224420804236
harmonic strict lower bound in units of 10^-12 6224440020976
Every coefficient verified
~~~

The independently enclosed action of the second form is between 6.224440020976810198 and 6.224440020976810199. These are bounds on the integral of the chosen form. Only the lower endpoint gives a lower bound on filling area.

## Crossing angles at a hypothetical strict minimum

[Companion paper](pencil.pdf) · [TeX source](pencil.tex) · [Symbolic checks](check_pencil.py) · [Previous four-loop result](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8128756628)

An orientable counterexample would yield a strict minimum of the closed odd-genus problem with area below 2π. Antipodal gluing and minimization can decrease area. The second paper gives necessary properties of such a minimum.

1. Three loops pass through a random point, sampled conditionally and independently there. A fourth independent loop crosses all three on the event in Theorem 1.1. With positive probability their three oriented crossing cosines against the fourth loop cannot be values of one linear functional of their unit tangents at the common point. The round model always passes this test. Equation (1.7) measures the discrepancy by three independent loops, with a zero convention on misses. Equation (1.8) measures it by least squares using actual meetings alone.
2. The proof of Theorem 1.1 uses a second variation, polarization and a rank-two projection. Theorem 3.1 also gives a finite obstruction to realizing absolute cosines by unit vectors in any real Hilbert space. All but two of the loops can be taken arbitrarily close in the C¹ topology. The sample size may depend on the law and on the required proximity.
3. Theorem 4.1 recovers a loop weight from its conditional average oriented tangent when the weight has zero integral on every noncharacteristic free homotopy class. Proposition 4.2 gives the curvature identity behind the result.
4. Theorem 5.1 improves the mean area estimate for neighborhoods of loops at every radius strictly inside the small-radius range. Proposition 5.4 compares the mean squared sine of distance with its round expression.

A proof that the interpolation holds almost surely at these minima would settle the conjecture. This compatibility question is open. The companion paper yields no new unconditional numerical bound.

Run the symbolic checks with Python 3.10 or later and SymPy 1.13.3, with assertions enabled.

~~~sh
python3 -B check_pencil.py
~~~

To rebuild the papers after extracting the files above, run the following with TeX Live, including newtx, embedfile and latexmk.

~~~sh
cp replay/verifier.zip .
latexmk -pdf -halt-on-error orientable.tex
latexmk -pdf -halt-on-error pencil.tex
~~~

The analytic and geometric arguments in both papers are written proofs. The programs check the finite certificate and selected identities. Neither paper has been formalized in Lean.
