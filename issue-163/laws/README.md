# Positive conditional laws below hemisphere area with all smooth transport identities

[Paper](laws.pdf) · [TeX](main.tex) · [Bibliography](references.bib) · [Source ZIP](laws-source.zip) · [Symbolic checks](anc/check.py)

This note studies a relaxation of the oriented filling problem. A sample consists of a profile, its formal spatial derivatives and a positive projection matrix at a prescribed point of the hemisphere. The two identities in (1.3) are required for all smooth tests of position and profile.

- **Theorem 1.1** constructs such probability laws with area strictly below 2π. The maps and inverse matrices are uniformly bounded. A population of probability of order ε² has derivatives differing from round data by order one. This explains why a mean square estimate alone cannot justify a uniform perturbation argument.
- **Theorem 7.1** gives finite laws when testing to any fixed polynomial degree. For degree two, 25 profile values with rational weights suffice. The finite example fails unrestricted smooth transport.
- **Theorem 8.1** proves the sharp bound under locally Lipschitz dependence of the derivative on position and profile, with the bounds in that theorem. The transport equations reconstruct global disks.
- **Proposition 9.1** treats the original vertical disks of Peng and Wu separately. The positive laws use a different distribution of derivatives.

These statements do not produce an ordinary one-turn surface of area below 2π. The covering degree and signed multiplicities of an actual filling remain essential.

## Reproduction

The check uses Python with SymPy and verifies algebraic identities in the argument. The proof is in the paper.

~~~sh
latexmk -pdf -halt-on-error main.tex
python anc/check.py
~~~
