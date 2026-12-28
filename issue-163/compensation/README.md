# Fourier compensation and antipodal distances in circle fillings

[29-page paper](compensation.pdf) · [Source ZIP](compensation-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksum list](SHA256SUMS)

This expanded paper includes the logarithmic estimates and the disk examples in Sections 1–7. Sections 8–10 give the following developments for orientable fillings of arbitrary genus.

- For actual antipodal distances, their half sum minus π/2 and their half difference have orthogonal gradients. Proposition 8.1 uses this to localize the signed error. Theorem 8.2 controls the variation of the antipodal excess on connecting curves.
- Proposition 8.4 excludes both examples of logarithmic sharpness from the canonical distance class for all sufficiently small parameters, in every smooth metric. Corollary 8.5 shows that zero negative-frequency energy for the canonical family forces the marked round hemisphere.
- Theorem 9.1 subtracts adjacent Fourier equations after signed change of variables through a disk map. This cancels its first-order distortion, including in the presence of multiple sheets. On any fixed interior disk the resulting compensation estimate requires small deviations from the round profiles. Theorems 9.3 and 9.4 allow deviations up to the equator with explicit decay assumptions.

The assumptions in Section 9 are sufficient conditions. They are not known to follow from the area hypothesis of a possible counterexample. The unrestricted sharp inequality remains open.

## Reproduction

Extract the source ZIP containing main.tex and references.bib. With TeX Live, run the following from that directory.

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

This paper uses no numerical certificate.
