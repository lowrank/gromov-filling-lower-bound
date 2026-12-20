# A radial Fourier lower bound for the filling area of the circle

**Theorem 1.1.** The infimum of the areas of compact connected orientable Riemannian surfaces isometrically filling the intrinsic circle of length 2π is greater than 6.182433977151. There is no upper bound on the genus in the hypotheses.

The paper is in **radial_fourier.pdf**. It includes the reference verifier in Appendix A and the main compressed JSON certificate as a PDF attachment. The TeX source is **radial_fourier.tex**. The numerical part of the proof is computer-assisted. No Lean formalization or claim of numerical optimality is made.

## Verify the theorem

From this directory, run the following with Python 3.10 or newer. Only the standard library is needed.

~~~sh
cd supplement
python3 -B check_main.py issue163_radial72.json.gz
~~~

The reference verifier checks the exact inequalities of Lemma 6.1. It prints the four integers below and the word *verified*.

~~~text
144 112479679441822877881889 272060288732936532867564640532859574772977599 4856699262161894373568342271854373329067364978
verified
~~~

The fields give the number of endpoint matrices, the largest reciprocal residual after scaling, the smallest mean bound slack after scaling, and the smallest integer pivot. The last line requires the strict rational enclosure for the boundary action. The passage to the area bound is given in the proof of Theorem 1.1 in Section 6.

The SHA-256 digest of the decompressed main JSON file is

~~~text
c1cd04cb8d0e6f0daa33998d55a9e3bbe6d7ee2629886204a4c54adad0d66fdc
~~~

To use the PDF attachment alone, run the following in an empty directory containing the paper. The first command uses Poppler. Copy the two listings of Appendix A into one file named check_main.py, or use the identical file in the supplement.

~~~sh
pdfdetach -save 1 radial_fourier.pdf
python3 -B check_main.py issue163_radial72.json.gz
~~~

## Further checks

Run these from the supplement directory. The first two commands also reproduce Table 2, including the rigorous enclosures for the equatorial strip on the hemisphere. The third command uses NumPy and python-flint to verify the main certificate by an independent integer congruence test.

~~~sh
python3 -B issue163_radial.py issue163_radial72.json.gz
python3 -B issue163_radial.py issue163_radial60.json.gz issue163_radial98.json.gz
python3 -B issue163_radial_audit.py issue163_radial72.json.gz
~~~

The file issue163_radial_results.txt contains the recorded results and digests. The optional search is described in Section 7 and Appendix B. The reference verification is independent of the search.

## Build the paper

Run the following from the directory containing the TeX source, keeping the supplement directory beside it. A TeX Live installation with amsart, newtx, PGF/TikZ, fancyvrb and embedfile is sufficient when the usual supporting packages are installed.

~~~sh
latexmk -pdf -halt-on-error -interaction=nonstopmode radial_fourier.tex
~~~

The source also compiles without the data. In that case the resulting PDF omits the attachment. The original short announcement is available in [issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-7896027573).
