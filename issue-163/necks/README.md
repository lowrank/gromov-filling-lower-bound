# Green functions and the first area correction for networks of long conformal cylinders

[Paper, 21 pages](necks.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](necks-source.zip) · [Symbolic checks](anc/check.py) · [Graph solver](anc/graph.py)

## Results

The area is the infimum in a specified conformal class of metrics on the quotient for which each point of the orientation double is at distance at least π from its deck image.

- Theorem 1.1 computes the first area correction for a round sphere with a fixed number of pairs of long cylinders. Each term is the squared spherical distance between the actual lifts joined by the sewing, divided by the height parameter. The estimate is uniform in the twists.
- Theorems 1.2 and 6.1 locate a loss in the Green function method. The equilibrium energy detects less than half of the leading increase. Optimizing the distribution of poles for the gradient test still loses a positive fraction for each fixed configuration. Section 6 computes its coefficient by an interval problem and gives a convex envelope formula.
- Theorem 7.1 covers a fixed finite network on fixed closed components. The first correction minimizes a quadratic cost under simultaneous path constraints. For a two-terminal network attached to the sphere and its disjoint twin this gives squared distance times effective conductance. The rescaled longitudinal profiles of almost minimizing metrics converge in squared mean.
- Theorem 8.1 gives a finite estimate with explicit constants. Corollary 8.2 allows a growing number of cylinders in the asymptotic. Corollary 8.3 gives strict comparison above 2π even with exponentially many handles in the specified equatorial examples.

These estimates concern particular degenerations. The comparison over all conformal structures of odd Euler genus is open.

## Reproduction

Extract the source ZIP in a fresh directory. With TeX Live, latexmk, Python 3 and SymPy run

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
python anc/graph.py
~~~

The symbolic checks cover the spherical and cylinder identities, the interval kernel and explicit constants. The graph solver uses rational arithmetic from the Python standard library. It enumerates simple paths and active constraints for small terminal networks, with distances in units of π and energy in units of π². The analytic estimates are proved in the paper. In this directory use `sha256sum -c SHA256SUMS` to check the release.
