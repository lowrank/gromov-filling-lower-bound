# Extremal Fourier profiles and the filling area of the circle

[Ten-page paper](switches.pdf) · [Source ZIP](switches-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksum list](SHA256SUMS)

The circle has length 2π. Let Aₘ be the infimum for orientable fillings admitting an antiperiodic family of spatially 1-Lipschitz profiles with the prescribed tent trace, slopes ±1 and at most m switches per half turn. All genera are allowed. Theorem 1.1 gives the following results.

- The unrestricted infimum is the limit of Aₘ as odd m increases. The cost of restricting to m switches is at most π²/m.
- A₃ = 4π²/(3√3). The lower bound uses a triangle of covectors. An equilateral triangle with a boundary collar approaches equality.
- A₅ ≥ 2π²/3.074 > 6.42. This is a restricted estimate. Its proof uses integer arithmetic.
- For any admissible family on any filling of area at most 6.42, positive area must lie a uniform distance inside the joint range of the first, third and fifth Fourier coefficients. Section 7 gives the weak limit argument. Section 8 proves a finite-scale inequality and explicit separation, with very small constants.

The general lower bound of 2π remains open. A pointwise test can lose information when it uses an extremal profile while treating the spatial gradients at different labels as independent. On intervals of exact slope ±1 these gradients coincide almost everywhere. Theorem 8.1 uses the average of the upper and lower Lipschitz envelopes to obtain exact affine intervals from approximate saturation.

## Reproduction

Extract the ZIP and run the following from the directory containing main.tex with a standard TeX Live installation and Python 3.9 or later. No optimization package is required.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
python3 anc/audit.py
~~~

[The verifier](anc/check.py) reads [two integer tables](anc/tables.json), checks the normalization and weights, and tests 136 matrices of order six and 3,876 of order ten by integer elimination. [The second check](anc/audit.py) forms the weights from antiperiodic sign lists and tests the complex principal minors by permutation expansion. Neither program verifies the analytic reductions in the paper. The paper contains the proof of those reductions and the specifications of the tables and integer test.

The PDF is built separately. The source ZIP contains main.tex, references.bib, two Python files and a JSON file under anc/.
