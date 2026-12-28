# Isometric chords of an integral minimizer for the circle filling problem

[Paper, 12 pages](chords.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](chords-source.zip) · [Exact examples](anc/check.py)

## Main points

The competitors are integral two-currents with the prescribed tent boundary in the compact space of antiperiodic 1-Lipschitz profiles. Area uses the largest inscribed ellipse in each tangent norm. Every ordinary orientable filling gives such a competitor with no increase of area. A lower bound in this problem is therefore sufficient for the ordinary inequality.

- Theorem 1.1 constructs a probability on isometric boundary chords inside any minimizer. Time occupation gives normalized area including integer multiplicities. The conditional velocities have isotropic second moment. Almost surely the interior of a sampled chord avoids the boundary.
- Theorem 1.2 bounds transverse intersections while retaining the multiplicity at the point of intersection.
- Theorem 6.1 gives local upper bounds on the area and on the endpoint measure weighted by reciprocal chord length. On any Borel set of labels at least one eighth of that endpoint measure comes from chords of length at least π/2.
- Proposition 8.1 and Corollary 8.2 locate the shorter chords and constrain their crossing partners.

Uniform angular distribution and antipodal endpoints would give the sharp bound by Theorem 1.2. Both remain additional hypotheses.

## Reproduction

Extract the source ZIP and run with TeX Live, latexmk and standard Python 3.

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~

The script enumerates finite cyclic endpoint configurations and checks the longitude inequality on a rational grid. The paper proves the general statements. To verify this directory run `sha256sum -c SHA256SUMS`.
