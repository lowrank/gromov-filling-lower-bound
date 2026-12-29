# Negative curvature and branching at an extremal one-sided systole

[Paper, 21 pages](curvature-tubes.pdf) · [Source ZIP](curvature-tubes-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Symbolic checks](anc/check.py)

In a fixed conformal class on a closed nonorientable surface, minimize area over smooth positive factors that give every orientation-reversing loop length at least π. The limit of the length factors in L² is denoted by σ. Curvature here is the distribution given by reference curvature minus the reference Laplacian of log σ, with the reference area element included.

## Results

* **Theorem 1.1** assumes log σ is integrable and the curvature is a signed Radon measure. If its negative part has mass at most a constant times r² log²(e/r) in every reference ball of small radius r, the surface is a projective plane and the minimum area is 2π. This includes a distributional upper bound on the Laplacian of log σ by a nonnegative function f with exp(c√f) integrable for some c greater than zero.
* **Theorem 1.2** gives a criterion on neighborhoods of short arcs of sampled shortest loops. Averaging translations controls positive curvature using the negative part. The proof obtains a positive continuous length factor and constructs the flow on the supports of two stationary path laws.
* **Theorem 1.3 and Corollaries 10.1 and 10.2** describe the concentration necessary at a smaller minimum. Under the stated regularity, including a log factor with two weak derivatives in L to the power 4/3, one particular shortest loop has short arcs approaching a single point with a lower bound on negative curvature at every sufficiently small dyadic scale.
* **Proposition 11.1** gives a closed example with a unique shortest odd loop. Raising the logarithmic power from 2 to any larger exponent permits branching into locally minimizing geodesics. The shortest loop alone cannot give uniform spatial occupation, so this example does not establish sharpness among conformal minimizers.

The negative curvature condition has not been established for general extremal limits. The unrestricted orientable circle filling bound remains strictly above 6.224444164378.

## Verification

In the repository directory verify the release with `sha256sum --check SHA256SUMS`. From the extracted source ZIP, use a Python 3 environment with SymPy and run

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The separate checker tests rational exponent comparisons and symbolic formulas for the strip, angular coordinates and branching example. The analytic and topological arguments are written proofs. They have no Lean verification.
