# Radial transport of boundary drops in the filling area problem

[Paper, 32 pages](drop-transport.pdf) · [Source ZIP](drop-transport-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Example calculations](anc/check.py) · [Checksums](SHA256SUMS)

The sharp inequality A ≥ 2π for all orientable isometric fillings of the circle of length 2π remains open. This manuscript gives a necessary condition for a nonround filling of area at most 2π, in any genus. It does not improve the general numerical lower bound.

## The obstruction

For a boundary profile f, let tₚ be its largest drop after subtracting p times the interval length, divided by π. Let P be twice the integral of tₚ over prices from zero to one. For spherical profiles both values depend only on the horizontal radius. In particular the area distribution of the pair (P, tₚ) is supported on a curve.

**Theorem 7.3** gives an absolute constant c between zero and one. For each profile minimize the finite difference in (6.1) over all cutoffs and integrate the minimum against area, obtaining E∗. If a nonround filling has area at most 2π and E∗ is below c²/2, then (7.11) forces a common set of positive planar area in the distributions of (P, tₚ) for an entire interval of prices. The length of this interval and the length of the common set of P values are at least c. The density is at least c between drop heights E∗/c and c. No common radial normalization or bound on the length of the switching sets is required. The constant is not evaluated.

**Corollary 7.2** treats weak limits. Either there is a profile in the support with two disjoint intervals maximizing a positive drop at a positive price, or (7.1) gives a common strip reaching down to zero. The identity (7.7) in the proof comes from comparing angular fluxes at different prices.

## Other results

- **Theorem 1.1** proves the sharp bound under a signed integral condition and identifies the distribution of profiles at equality in the limit. Section 4 localizes the representing measures of the drop curves below a fixed price.
- **Theorem 2.1** shows that disjoint maximizers force a jump of optimal length at the same price or earlier. **Proposition 6.1** gives a test that uses drop values alone.
- **Theorem 6.2** bounds the area deficit using the error for one implicit normalization. **Corollary 6.3** eliminates that choice by comparing pairs of curves. It gives the existence of a fixed finite grid, without specifying a grid size.
- **Section 8** gives exact examples including asymmetric profiles with spherical drop curves. The appendix proves the local rigidity estimate used in the uniform conclusions.

## Reproduction

Extract the source ZIP and run the following commands with TeX Live and standard Python 3.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The optional script checks rational examples in Section 8. It accepts normalized piecewise affine profiles on an equally spaced grid through its Python functions. The argument for the theorems is entirely in the paper and has not been formalized in Lean. For the files in this directory run <code>sha256sum -c SHA256SUMS</code>.
