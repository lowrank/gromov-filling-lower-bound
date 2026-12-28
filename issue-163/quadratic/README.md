# Second moments and quadratic corrections in the circle filling problem

[Paper](quadratic.pdf) · [Source ZIP](quadratic-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

This paper examines two restrictions of the area problem. Neither gives the unrestricted sharp inequality.

- Theorem 1.1 and Corollary 3.1 give rigidity and area at least 2π for positive conditional laws satisfying the two transport identities, the projection equations and a quadratic directional derivative condition, with the stated bounds. Signed fibers with folds need not satisfy positivity.
- Theorem 4.1 computes the exact balance of the second variation. Corollary 4.2 rules out a strictly negative quadratic variation for uniformly controlled positive perturbations. It allows the probability law to vary with the parameter.
- Proposition 5.1 gives a smooth four-mode example showing the energy comparison by itself fails. The example satisfies the moment equations but does not establish a saving on a filling.
- Theorem 6.1 gives a local projection on spherical caps with height at least c for any c above the stated threshold near 0.39184253446. It gives the sharp local cap comparison for arbitrary multiplicities. Corollary 6.3 gives a metric criterion and rigidity. The argument does not apply to the full hemisphere.

## Reproduction

Use TeX Live and Python 3.10 or later. The two rational checks use only the standard library. The final, optional finite difference check requires NumPy.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check_modes.py
python3 -B anc/check_cap.py
python3 -B anc/compare_derivatives.py
~~~

The [mode calculation](anc/check_modes.py) checks the exact difference 113/3840. The [cap calculation](anc/check_cap.py) checks the two rational endpoints using a geometric series bound on the remainder. The [derivative comparison](anc/compare_derivatives.py) is a floating-point diagnostic. The paper contains the analytic arguments.
