# Circle filling area

| Paper | PDF | Submission ZIP | Editable files |
|---|---|---|---|
| Holomorphic moment constraints and the filling area of the circle | [23 pages](orientable.pdf) | [Source and ancillary files](orientable-source.zip) | [TeX](orientable/main.tex) · [BibTeX](orientable/references.bib) |
| Signed volumes of Fourier profiles and the filling area of the circle | [12 pages](orbits.pdf) | [Source and ancillary files](orbits-source.zip) | [TeX](orbits/main.tex) · [BibTeX](orbits/references.bib) |

Each submission ZIP is independent. Unpack the archives into separate directories. Each contains `main.tex`, `references.bib` and `anc/` at the top level. The papers have no code listings or embedded files. The PDF build uses only the TeX and BibTeX files. The auxiliary programs use Python 3.10 or later with the standard library.

## The orientable lower bound

The first paper proves that the infimum of the areas of orientable isometric fillings of the circle of circumference 2π exceeds **6.224440020976** in arbitrary genus. The analytic reduction is in Sections 2–8. Appendix A specifies the tables, works through a coefficient and gives a second integration rule.

Run these commands from a directory containing the source ZIP.

~~~sh
unzip -q orientable-source.zip -d orientable-build
cd orientable-build
latexmk -pdf -halt-on-error main.tex
python3 -B anc/trace.py anc --cell
(cd anc && python3 -B check_harmonic.py 4)
~~~

The first Python command is a short check of both recorded actions and one example. The last command is the full proof calculation. Its argument is a worker count. Omitting it selects one process. The main verifier checks 288 endpoint matrices and then recomputes 1,152 and 18,432 cubic controls. Its final three lines are

~~~text
frozen strict lower bound in units of 10^-12 6224420804236
harmonic strict lower bound in units of 10^-12 6224440020976
Every coefficient verified
~~~

The eleven data files are plain JSON. The polynomial coefficient lists for A, E, U and G are stored separately. The largest file is 2,488,479 bytes, below 4 MiB. Their concatenation in ASCII filename order has SHA-256 digest `33dda38f41723b18284dd3f6dbd8dacc9002d82b903825941dad3f65cd2ceaa4`. This is the digest in Appendix A. All scripts and tables needed to reproduce the numerical inequalities are supplied in the ZIP.

## Signed volumes

The companion paper gives a sufficient condition for the sharp bound. Theorem 1.1 uses signed volumes of triples of rotation-invariant polynomials. Theorem 2.1 bounds the possible deficit by a measure of oriented area remaining after cancellations. Theorem 7.2 gives a test using two entries of a specified list and a random linear combination of that list. At area at most 6.225 these tests can use the first 128 odd frequencies. The uniform lower bound on detected volume is existential. The sharp inequality in arbitrary genus remains open.

From the directory containing the second ZIP, run

~~~sh
unzip -q orbits-source.zip -d orbits-build
cd orbits-build
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check_orbits.py
~~~

This check covers the finite comparisons in Section 5, the numerical constants and the example Jacobian. The geometric and compactness arguments are written proofs.

Both bibliographies use BibTeX with the AMS style. Without latexmk the build order is pdfLaTeX, BibTeX, pdfLaTeX, pdfLaTeX, all on the job named `main`.
