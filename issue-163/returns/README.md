# Odd returns and the occupation of directions

[Main paper](returns.pdf) · [Reciprocal angular laws](dual.pdf) · [Recovery of the loop law](rank.pdf) · [Angular dimension](defect.pdf) · [Four papers, sources and checker](../returns.zip)

The [unrestricted orientable filling bound](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8082201103) remains strictly above **6.224080170559**. These results give necessary properties of a counterexample to the sharp bound 2π.

## Why the missing directions matter

The [closed extremal construction](https://github.com/lowrank/gromov-filling-lower-bound/blob/6f62d04c02f3872593896dfa00e0f05658a60d92/issue-163/extremal/extremal.pdf) starts from an orientable isometric filling of area below 2π. Its closed minimum C may be smaller than the area of that filling. A probability of shortest one-sided loops has uniform spatial occupation and isotropic second moments. At each point take the density of the absolutely continuous part of the tangent line law relative to uniform angular probability. Let p be the mean angular fraction where this density vanishes. The [previous estimates](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8084568260) use an upper bound on p to deduce an area bound. For purely singular occupation p equals one, leaving that test vacuous.

## Two exact ways to measure p

Write Ω for normalized physical area times uniform tangent line probability. Theorem 1.1 of [Odd returns](returns.tex) gives both characterizations.

1. The largest mass of shortest one-sided loops whose normalized occupation is bounded by Ω is exactly **1 − p**. The definition of admissible weak geodesics is in Section 1.
2. On the orientation double, take smooth real functions on tangent lines bounded in modulus by one, supported off the finite exceptional set, and odd under the deck involution. With G denoting differentiation in physical time along geodesics, one has

~~~math
p=\sup_f\int \left(f^2-|Gf|^2\right)\,d\Omega.
~~~

The supremum is unchanged after deleting any finite initial segment of the angular Fourier modes. On every one-sided loop the first inequality needed for this formula is the ordinary Wirtinger inequality on the double period. For the opposite inequality the paper constructs functions that distinguish the missing directions and have vanishing derivative in mean square in the limit.

A mass of at least 7/8 in the first test, or an upper bound of 1/8 in the second, implies **C ≥ 1188942π/599375 > 6.231777189**. Establishing either hypothesis in general remains open.

## A test that survives purely singular occupation

A stationary Liouville realization samples complete weak geodesics with law Ω in position and line at every time. An odd return means that at two different times their lifted tangent lines agree after applying the deck involution. Such realizations exist. The conclusions apply to every realization, with no assumption of uniqueness of a geodesic flow.

Let β be the probability of both events below.

- The trajectory has no odd return anywhere in time.
- Its length-π segment starting at time zero fails to minimize between its lifted endpoints.

By Theorem 5.2 of the main paper, if C ≤ 6.231422973, β exceeds the corresponding entry in the table. Here k is the first nonzero positive projective Fourier index. The earlier order bound excludes larger k at this threshold.

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| β exceeds | 6.957% | 15.161% | 25.161% | 36.335% | 48.285% | 60.759% | 73.599% | 86.702% |

For purely singular occupation, the conserved phase of the analytic transform is uniform at almost every point. Its binary digits give infinitely many independent fair signs conditional on position. Section 5 also bounds failure of minimality at almost every phase of an explicit arc occupying between 25.798% and 25.799% of the phase circle. The conditional probability bound is given by Theorem 5.1.

## Companion results

- [Reciprocal angular laws](dual.tex) proves that replacing the analytic transform by its reciprocal reverses the crossing discrepancy, retaining at least 1/56 of its magnitude. Section 4 constructs stationary trajectories. Section 6 proves the arc estimate using the tangent line to the squared cosine.
- [Recovery from homology](rank.tex) shows that at a typical point and tangent line the entire sampled unmarked loop is determined almost surely. The family of isotropic minimizing laws on a fixed metric has finite affine dimension, bounded by the negative index of a real matrix of mod-two intersections.
- [Angular dimension](defect.tex) proves that the lower local dimension of the angular measure is constant at every phase of almost every sampled loop, with the representatives specified there. The upper dimension is constant at almost every phase. Under the full lower dimension hypothesis, persistent mean logarithmic derivative energy forces a positive measure on exceptional directions and nonclosability of the local index form. The paper does not exclude this possibility.

## Reproduction

Run these commands in the extracted directory. The [checker](check_returns.py) uses only the standard library in Python 3.9 or later. It checks the rational comparisons for the table, the phase arc and the conditional area threshold. The analytic results are written proofs and have not been formalized in Lean.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_returns.py
latexmk -pdf -interaction=nonstopmode -halt-on-error returns.tex dual.tex rank.tex defect.tex
~~~
