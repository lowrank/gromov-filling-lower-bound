# Green functions and the filling area of the circle

[Paper, 16 pages](green.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](green-source.zip) · [Symbolic checks](anc/check.py)

## Main points

Take the orientation double of a closed nonorientable surface. Its conformal structure and deck transformation determine the odd Green function with logarithmic poles of opposite signs. All the tests below are normalized on the unit sphere.

- Theorems 1.1–1.3 prove a uniform gap for the weighted area at every pole of a nonround admissible surface of odd Euler genus and area at most 2π. The marked version has a transport term for harmonic measure. The gap constant is existential. Sections 3–5 prove stability of the area of bands under an integrated error in the differential.
- Theorem 6.1 constructs the unique symmetric probability of constant potential for the hyperbolic cosine of the Green function. Testing one probability of energy at most π/2 would prove the sharp lower bound for that conformal class.
- Theorem 7.1 keeps a variance term which is strictly positive in positive genus. Theorem 7.2 improves even the best choice of pole distribution by a smooth divergence-free correction on a set of poles. Equation (7.7) gives an explicit decrease in terms of one test function.
- Theorem 7.3 identifies the infimum over smooth pole densities and finite lists of smooth co-closed corrections with π² divided by the infimum of admissible quotient areas in that conformal class. The proof preserves the prescribed point sources.

The open step is a uniform upper bound of π³ on the infimum of the **unnormalized squared norm** in Theorem 7.3 for all the relevant doubles. The strict decreases depend on the conformal class and do not give that bound.

## Reproduction

Extract the source ZIP in a fresh directory and run the following with TeX Live, latexmk, Python 3 and SymPy.

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~

The script checks the spherical normalization, a weighted variance identity, the polar divergence formula, the polynomial comparison and the algebra of the gain. The mathematical existence and rigidity arguments are in the paper. The bibliography links to fixed versions of the earlier manuscripts. To check the files in this directory run `sha256sum -c SHA256SUMS`.
