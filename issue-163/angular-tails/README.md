# Angular concentration and one-sided returns on surfaces with Sobolev metrics

[Paper, 20 pages](angular-tails.pdf) · [Source ZIP](angular-tails-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Symbolic checks](anc/check.py)

For a closed nonorientable surface, normalize the shortest orientation-reversing length to π. The new result concerns the closed variational problem motivated by orientable fillings of the circle. The unrestricted orientable filling bound remains strictly above 6.224444164378. The general 2π inequality is open.

## Main results

* **Corollary 9.2** shows that local conformal maximality of the square of the one-sided systole divided by area, for a C¹ logarithmic length factor with unique geodesics from initial data, forces the projective plane and area 2π. This includes bounded measurable curvature under the Sobolev assumptions of Proposition 8.4. The proof allows a finite exponential moment of absolute curvature.
* **Theorem 1.1** starts with a stationary law of one-sided returns of length π with uniform spatial occupation. Under the continuous flow hypotheses (F), the returning law has full support and every directed state returns. Section 8 proves this by comparing the signs of the transverse displacement after one and two turns. Proposition 8.2 allows a Hölder continuous log factor with one weak derivative in L², retaining the flow hypotheses.
* **Theorem 1.2** assumes a logarithmic length factor with two weak derivatives in Lᵖ for p greater than one, without a common flow. It excludes all singular angular mass and forces divergence of the normalized spatial tail norms for nonuniform directions. The proof uses a pair of positive trajectory measures and opposite conclusions for the Jacobi equation.
* **Corollary 9.3** applies to a positive continuous limit of a smooth minimizing sequence in a fixed conformal class. It constructs the required loop law and identifies additional conditions necessary for a closed minimum below 2π.

A general limit of the length factors in the Sobolev space with one weak derivative in L² need not have an everywhere positive continuous representative. Establishing enough regularity or controlling geodesic branching in the general extremal problem remains open.

## Reproduction

In the repository directory, verify the release with `sha256sum --check SHA256SUMS`. The ZIP contains main.tex, references.bib and anc/check.py. From the extracted ZIP run

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check.py
~~~

The checker uses SymPy. It checks the graph variation, frame brackets, angular identities, potential derivatives and a scalar integral. The geometric and analytic arguments are written proofs. They have no Lean verification.
