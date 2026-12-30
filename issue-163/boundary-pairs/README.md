# Separate collapses and changes of minimizing paths in circle fillings

[Paper, 63 pages](boundary-pairs.pdf) · [Source ZIP](boundary-pairs-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Arithmetic checks](anc/check.py) · [Checksums](SHA256SUMS)

The boundary is an isometric copy of the intrinsic circle of length 2π. All surfaces are orientable. The general bound A ≥ 2π remains open.

## A quantitative genus-one inequality

**Corollary 11.7 on page 40** proves that the area of every genus-one filling exceeds 2π by at least 10⁻⁸ times the square of the infimum of nonseparating loop lengths. The power two is sharp. The numerical coefficient is conservative.

The proof in Theorem 11.6 begins with the hyperelliptic argument of Bangert, Croke, Ivanov and Katz. Both outer parts of a tilted great semicircle approach the same branch value after a half turn is identified. Each has a lower length bound from odd monodromy. The middle part then forces a positive mean excess unless two branch values are close. A loop enclosing the closest pair lifts to a short nonseparating loop.

## What this gives after cutting

Cut a genus g filling along g − 1 disjoint circles with connected complement. In the resulting surface N allow free travel on each new boundary separately, including keeping the two copies of the same cut distinct. Write I for the integral over the original boundary of the distance lost between each point and its antipode. Write σ for the least cost, interpreted as an infimum, of a closed chain representing a nonzero mod-two homology class after capping the new circles.

* **Corollary 11.8** gives area(N) ≥ 2π + 10⁻⁸ σ² − I. Subsection 11.4 illustrates the saving over charging the maximum loss in every direction.
* **Theorem 11.9** gives A ≥ 2π with rigidity if I is below c g⁻⁵ᐟ² for an absolute c > 0. The threshold also has a version using the sum of seam diameters. The constant c is existential. This test does not require the inequality I ≤ 10⁻⁸ σ².
* **Theorem 11.10** gives a higher-genus comparison using an integral cost for making the double symmetric. Existence of a sufficiently inexpensive cut system or symmetry on every hypothetical smaller filling is unresolved.

Sections 10–11 and the appendix contain the geometric comparison. They can be read after the profile definitions in Section 1.

## The maximizing paths

**Theorem 9.1** simultaneously minimizes all the maximal drops after a price is charged for interval length. **Theorem 12.2 and Corollary 12.3** show that for a nonround filling of area at most 2π, at every sufficiently small prescribed drop, minimizing paths in different homology classes must tie on a set of uniformly positive projected length. The price can depend on position. The uniform conclusion concerns the size of the set. The jump bound in Proposition 12.4 depends on the surface.

**Theorem 14.3** requires two oppositely oriented parts of the surface to cover the same region of mean-drop and single-price coordinates when the integrated finite-difference error is small. Sections 2–8 include the underlying signed area comparison.

## Reproduction

Extract the ZIP, then use TeX Live with latexmk and Python 3.8 or later.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The optional standard-library script checks the rational examples in Section 8, the ellipse estimate in Subsection 11.4, and the arithmetic for the constants in the genus-one and symmetry proofs. The mathematical proofs are in the paper. They have not been formalized in Lean. To check the files in this folder run <code>sha256sum -c SHA256SUMS</code>.
