# Angular regularity and the cost of finitely many slope switches

[Paper](transport.pdf) · [Source ZIP](transport-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Scalar checks](anc/check.py) · [Checksums](SHA256SUMS)

Theorem 1.1 controls half a derivative in the angle of the spherical gradient. Its proof uses signed sums over the fibers of a marked map to the hemisphere and a spherical harmonic estimate for integration along great circles. Folds and arbitrary genus are allowed.

- Theorem 1.2 gives A + 2E ≥ 6π + c/m if the profiles have at most m slope switches per half turn. Here E is the Dirichlet energy of a marked map to the hemisphere. For disks admitting a conformal map with the prescribed marking, the restricted area excess has sharp order 1/m. For general surfaces this is an estimate involving both area and energy.
- Theorem 5.1 controls the distortion integral Q of the spherical projection by 49.1 times the nonnegative defect S. The proof combines two third-harmonic identities and estimates the two parts of each complex differential separately.
- Proposition 6.1 exhibits a measure of mass less than 2π on locally realizable data satisfying the Jacobian identity with every target weight, both weighted third-mode identities and the conditional first moments. It violates transport of the second moment. It is not a filling.
- Proposition 7.1 gives the missing second-moment identity with an arbitrary weight in height. Every counterexample to the area inequality must satisfy T > Q/72, where T is the height-weighted integral of squared distortion defined at the start of Section 7.

The unrestricted sharp area inequality remains open.

## Reproduction

From the extracted ZIP with TeX Live and standard Python 3.10 or later run

~~~sh
latexmk -pdf -halt-on-error main.tex
python3 -B anc/check.py
~~~

The script checks polynomial identities, rational inequalities and constants. The geometric and analytic proofs are in the paper.
