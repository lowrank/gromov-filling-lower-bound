# Conformal caps and a nonlinear Fourier identity for circle fillings

[46-page working paper](analytic-extensions.pdf) · [Source ZIP](analytic-extensions-source.zip) · [TeX](main.tex) · [BibTeX](references.bib) · [Checksums](SHA256SUMS)

The sharp inequality for general orientable fillings remains open. This analytic work is independent of the [computer-assisted lower bound of 6.224440147550](../radial-energy/radial-energy.pdf). It uses no numerical certificate. The proofs are on paper and have no Lean formalization.

## Two boundary labels and the loss in the area estimate

Section 7 starts on page 19 and uses the profiles defined in Section 2. It can be read separately from the Bergman kernel argument.

* Theorem 7.1 expresses area minus 2π as a nonnegative slack S, twice a nonnegative weighted energy q, and twice the real part of a mixed integral. Only the mixed integral can lower the bound.
* Proposition 7.3 on page 22 identifies the full signed distribution of two coordinates for almost every fixed boundary label. It gives uniform rectangle area. Equation (7.14) controls the energy near the two horizontal edges.
* Theorem 7.4 and Lemma 7.7 compare two angular labels. One is selected near a peak of the profile. The second may be at any angular scale. Summing the estimates gives a bound of C q^(5/6) log(e/q)^(1/3) on the mixed term for 0 < q ≤ 1.
* Proposition 7.8 on page 28 optimizes over all positive Fourier modes. The squared norm N of the remaining negative modes satisfies N ≤ C (q log(e/q))^(2/3) for 0 < q ≤ 1. Either N ≤ q or N ≤ 2S would give the sharp area bound. Both are sufficient conditions. Their general validity is unknown.
* Proposition 7.9 proves the sharp inequality with rigidity for label-independent height. Proposition 7.10 constructs a local violation of the proposed pointwise bound for each nonconstant height coming from a smooth regular profile. The local construction does not give a counterexample to the filling conjecture.

## What happens if the cap is reparametrized

Sections 1–6 include the fixed-marking argument and the appendix contains the local comparison used there. Theorem 8.1 extends the sharp small-kernel criterion when most of the boundary length in the new angular coordinate has uniformly small logarithmic energy at a fixed scale. On a fixed positive-genus surface Theorem 8.5 gives the rate of decay of the kernel in terms of a trace capacity. Proposition 8.4 constructs smooth changes of marking which move each point through an arbitrarily small angle and drive the kernel to zero. The required control of concentration cannot be inferred from small angular displacement.

## Build

Extract the two source files into one directory and run

~~~sh
latexmk -pdf -halt-on-error main.tex
~~~

The ZIP contains only main.tex and references.bib. From the repository directory, verify the distributed files with `sha256sum --check SHA256SUMS`.
