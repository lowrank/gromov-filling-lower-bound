# Short cuts and quadratic stability for circle fillings

[Paper, 26 pages](short-cuts.pdf) · [Source ZIP](short-cuts-source.zip) · [TeX](main.tex) · [Bibliography](references.bib) · [Arithmetic checks](anc/check.py) · [Checksums](SHA256SUMS)

The circle has length 2π and its shorter arc distance. Write h for the area of an orientable isometric filling minus 2π. All cut lengths use the given metric. The infimum length of a simple nonseparating interior circle is ℓ. In genus two, L₂ is the infimum total length of two disjoint simple interior circles whose joint complement is connected.

## Results

- Theorem 1.1 gives h ≥ (L₂ − ℓ)²/78² − ℓ²/π for every genus-two filling. In particular h ≥ 0.000006 L₂² when L₂ ≥ 46ℓ. When ℓ < 10⁻⁹⁰ the stronger bounds h ≥ ℓ²/23200 and h ≥ L₂²/371200 hold regardless of the ratio. Section 10 gives examples showing that the exponent two is sharp. The absolute cutoff is very small.
- Theorem 1.2 gives h ≥ ℓ²/10⁶ in any positive genus under the indicated conformal Möbius band hypotheses. It also bounds the length of a complete cut system.
- Theorem 1.3 applies to any degree-one Lipschitz map of a closed oriented surface to the unit sphere. If the integrated squared distance of its differential from oriented isometries is D, loops shorter than s span a coisotropic subspace of mod-two homology for every s > 20√D. Equivalently, any two classes pairing trivially with all these loops must pair trivially with one another.
- Theorem 1.4 treats physical cuts which leave a nonorientable surface capping to the projective plane or the connected sum of three projective planes. The hypotheses include explicit bounds on the rim lengths and area excess.
- Proposition 4.1 retains angular variation in the signed flux estimate. Theorem 1.5 gives a sufficient criterion involving the projection onto gradients of twice the antiholomorphic differential of an odd degree-one map on the orientation double. The criterion still gives a positive remainder at projection ratio 1/2.
- Corollary 8.2 proves ℓ² ≤ 78² h for every genus-one filling. Section 10.3 identifies necessary conditions for a genus-two filling with h ≤ 0.

The unrestricted genus-two comparison with 2π remains open.

## Reproduction

Run these commands in this directory or in the extracted source archive.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The PDF build uses pdfLaTeX, BibTeX, the AMS packages, New TX and TikZ. The script uses the Python standard library and rational arithmetic. It checks polynomial and angular identities and selected numerical margins. All proofs are in the paper. The checks do not constitute a formalization. The archive contains just the TeX file, bibliography and ancillary Python file. To check the distributed files from this directory, run the following command.

~~~sh
sha256sum --check SHA256SUMS
~~~
