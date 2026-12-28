# Integer slices and the cost of additional sheets in circle fillings

[Paper](slices.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](slices-source.zip) · [Finite examples](anc/check.py)

For an oriented filling with boundary degree d write a for its area divided by d. Let a(t) be the area per turn where the profile is farther than t from all hemisphere profiles, measured in uniform distance.

**Theorem 1.1** gives absolute positive constants b, γ, c, C for which

~~~math
 a(b)<\gamma \quad\Longrightarrow\quad
 a+C\mathcal W(F)\ge 2\pi+c\,a(b).
~~~

The discrepancy compares each normalized signed fiber of a Lipschitz map to a plane or sphere with integer point masses. Moving a charge costs its absolute value times distance in profile space. The integrated cost is divided by the square of the Lipschitz constant before taking the supremum. It vanishes in degree one. The test uses more information than the earlier scalar winding observable D. Equation (10.1) concerns the unrestricted estimate, which remains open.

- Lemma 2.1 connects this cost to the average distance between two random points of a positive fiber. For a small balanced signed fiber it equals the ordinary minimum transport cost.
- Sections 3–8 prove a uniform comparison using a probability measure dominated by the positive sheets at each projected point. The estimates control both deformation of the projection and the area distribution of the original profiles.
- Section 9 cuts out excursions. Averaging the grid shifts pairs opposite crossings. Corollary 9.1 gives rigidity under the smallness hypothesis.
- Theorem 10.1 identifies an endpoint with stability with infeasibility of one finite system for a suitably small fixed choice of b and a positive threshold η. The system requires a definite amount of area away from the hemisphere. Neither an effective choice of these constants nor an infeasible instance is known here. The equivalence does not assert that the sharp inequality alone implies stability.

## Reproduction

Run the following commands in the extracted source directory. The optional Python script uses the standard library. It checks finite examples of the forest, matching and grid estimates. The proof is analytic.

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~
