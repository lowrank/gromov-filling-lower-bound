# Simultaneous separation of two third harmonics in orientable circle fillings

[Eight-page paper](third-harmonics.pdf) · [Source ZIP](third-harmonics-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Scalar checks](anc/check.py) · [Checksum list](SHA256SUMS)

Theorem 1.1 applies to any orientable isometric filling of the circle of length 2π and any admissible profile family. D measures the distance of the ordinary third coefficient from the boundary of its conditional disk, in the normalization of equation (1.1). The quantity b is the distortion parameter of the spherical projection, obtained from the third harmonic after changing angles. If area is at most 6.225, the two conditions must occur at the same points.

| Conditions | Required area |
| --- | ---: |
| D > 10⁻³⁵ and b > 0.005 | > 0.62 |
| D > 10⁻³⁵ and b > 0.05 | > 0.465 |

The second set is contained in the first. The theorem gives the dependence on both thresholds. Theorem 1.2 gives a signed inequality for weak limits, including a positive cost for mass on the boundary of the conditional disk. An upper bound on the remaining interior distortion integral would be needed to prove the full inequality.

The proof first projects in the angular variable onto functions with a slightly smaller Lipschitz constant. This forces constant spatial gradients on long intervals near the boundary of the disk. The spherical projection then gives a smaller Jacobian bound on those profiles.

## Reproduction

Extract the source ZIP. From the directory containing main.tex run the following with TeX Live and standard Python 3.

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 anc/check.py
~~~

The optional rational check verifies the polynomial identities, signs and constants in the proof. The geometric and projection arguments are in the text. The PDF is separate from the source ZIP.
