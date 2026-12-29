# Open families of shortest loops at a one-sided systolic minimum

[Paper, 31 pages](open-families.pdf) · [Source ZIP](open-families-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Symbolic checks](anc/check.py) · [Checksums](SHA256SUMS)

On a closed connected nonorientable surface minimize area in one conformal class subject to length at least π for every orientation-reversing loop. An extremal law is a probability on shortest loops whose mean normalized arclength equals normalized area. Assume that the limiting log length factor has two weak derivatives in Lᵖ for some p greater than one and that the curvature is bounded above by a constant strictly below 4.

## Main results

* **Theorem 1.1** gives an open invariant set of unique shortest returns carrying the entire extremal law. Almost every sampled loop lies in an open two-parameter family. The boundary of the state support K has Liouville measure zero. No mean angular count or global continuity of the flow is assumed.
* **Theorem 1.3** locates the first separation of any two admissible trajectories on the boundary of K. Every neighborhood of each boundary state contains a state of K with more than one complete admissible continuation. The first separation may occur later along the trajectory. In the absence of any first separation the surface is a projective plane of area 2π.
* **Proposition 15.2** gives a necessary concentration of negative curvature at a first separation. The fraction of returning directions in shrinking angular windows, averaged using negative curvature on the corresponding strips, tends to zero. The windows have half-width equal to the square root of the product of the strip radius and the negative curvature integral in chart coordinates.

## Proof guide

Sections 2–8 give the extremal law, angular conservation and the flux through a fixed transverse section. Sections 9–13 study the length excess of a broken loop specified by two crossing points. A second variation with two cuts rules out degenerate endpoint dependence at flat upper contacts. Opposite linear tilts and maxima over growing rectangles show that the zero set of the excess is open at its density-one points. Section 14 constructs coordinates along the whole family. Sections 15–16 use the curvature integral on returning loops, flux through shrinking windows and the change of sign under the deck transformation.

The paper does not exclude branching on the exceptional boundary. The Sobolev and strict curvature hypotheses also remain additional assumptions in the reduction from arbitrary orientable fillings. The unrestricted orientable lower bound remains strictly above 6.224444164378.

## Reproduction

With Python 3, SymPy and TeX Live, extract the ZIP and run

~~~sh
python -B anc/check.py
latexmk -pdf -halt-on-error main.tex
~~~

The ZIP contains main.tex, references.bib and anc/check.py. The checker covers local identities for the round projective plane, the scalar comparison equation, changes of section, angular scaling and the intersection integral. The proof is analytic. There is no formal verification. In a checkout of this directory, run the following command to compare file hashes.

~~~sh
sha256sum --check SHA256SUMS
~~~
