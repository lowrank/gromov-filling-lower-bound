# The closed extremal problem for circle fillings

[Main paper](extremal.pdf) · [TeX](extremal.tex) · [All five papers and checker](../extremal.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

The unrestricted orientable lower bound remains [strictly above 6.224080170559](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8082201103). These manuscripts develop an analytic approach to the remaining gap. The sharp bound of 2π is open.

## Main argument

An orientable filling of area below 2π would give a closed nonorientable surface of odd Euler genus on which all orientation-reversing loops have length at least π. We minimize over this **larger** class, choosing the least odd genus giving a new minimum among smaller odd indices. The original marked circle need not survive. The lower bound for isometric fillings does not automatically apply to the closed minimum C.

| Main paper | Conclusion |
|---|---|
| Theorem 1.1 and Sections 2–3 | A strict minimum below 2π and below all smaller odd genera gives compactness of conformal classes and an isotropic probability law of shortest loops. |
| Theorem 4.1 | Even in a fixed conformal class the extremal length factor has one weak derivative in L². |
| Sections 5–8 | The loop equation and the angular moment equations give a nonzero holomorphic differential on the orientation double. The limiting distances define a compact length metric and each point is exactly π from its deck image. |
| Section 9 | The metric powers and the mean squared curvature of sampled loops satisfy integral estimates. |
| Theorem 10.1 | Local L² angular density and divergence of a reciprocal energy series force uniform directions. This proof only follows the sampled loops. |
| Proposition 11.1 | With no density assumption, the area deficit forces coincident directions or nonvanishing variation along the loops. |
| Theorem 11.3 | Every isotropic law from the main theorem has a strictly positive lower limit of the variation, including laws with atoms. |
| Section 12 | The first nonzero angular index k satisfies a strict area test. If C is at most 6.231422973, only k from 2 through 9 remain possible. This is a restriction on possible counterexamples. |

In Proposition 11.1, draw a point according to normalized area and two independent unoriented directions from its conditional distribution. Write ā for their probability of coincidence. The quantity T_N is the expected total variation over one loop of the positive angular Fourier sum equal to full weight through N, decreasing linearly to zero at 2N. Its derivative involves only the frequencies from N through 2N−1 in equation (19) of the paper, expressed there in a local frame.

~~~math
1-\frac{C}{2\pi}
\le \frac{\pi}{16}\liminf_{N\to\infty}T_N
+\left(\frac{1}{12}+\frac{2\pi}{9\sqrt{3}}\right)\bar a .
~~~

**Theorem 11.3 removes the need for an atomless hypothesis.** If T_N tended to zero on a subsequence, each loop would carry an almost surely constant weight given by the angular mass of its tangent. The weighted moment equations at k and k + 1 would force the first surviving moment to have constant modulus. This would give a flat length metric up to scale away from finitely many points, which cannot support the required occupation by one-sided loops.

Thus proving that the variation tends to zero along any subsequence for one such extremal law would settle the orientable inequality. The estimates for fixed moments do not yet give this decay.

## Companion papers

- [One-sided occupation with a Lipschitz geodesic flow](lowreg.pdf) proves rigidity for positive C² metrics and C¹,¹ metrics smooth to order two off a closed set covered by countably many regular C² curves. It requires no prior angular density assumption.
- [Endpoint chords and angular atoms](chords.pdf) bounds the limiting mean normalized separation below by 0.761667 for the path laws specified there. With the additional angular deficit bound in Theorem 1.1 the lower bound becomes 0.82906. For a crossing interpretation the last section specifies the extra identity and limit needed.
- [Collar area and antipodal concentration](radial.pdf) proves that the first-order collar area asymptotic 2πt + o(t) forces antipodal endpoints for the laws of Theorem 1.1, with the sequence limit taken before the collar limit. For near minimizers it also gives an inverse separation moment bound with constant 1 + √3.
- [A limitation of two families of level estimates](levels.pdf) proves a strict deficit for the specified closed Fourier forms with finitely many position frequencies and independently estimated level costs. The deficit concerns the proof method only.

The last three papers concern surfaces with boundary. Their endpoint laws are distinct from the closed loop law in the main paper.

## Reproduction

From the extracted directory, use Python 3.9 or later with the standard library. The script checks the rounded comparisons in the main paper and the two separation examples in the endpoint paper by rational arithmetic. It takes the earlier lower bound as an input only in the conditional example. The [original lower-bound certificate](../coupled_pole/README.md) is separate.

~~~sh
sha256sum --check SHA256SUMS
python3 -B check_constants.py
~~~

Rebuild the papers with a TeX Live installation including latexmk, AMS classes, newtx, microtype and xurl.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error extremal.tex lowreg.tex chords.tex radial.tex levels.tex
~~~

The mathematical proofs are in the manuscripts. The checker verifies numerical comparisons only. There is no Lean formalization of these arguments.
