# Weights on shortest loops and a four-loop test

[Thirteen-page proof](network.pdf) · [LaTeX source](network.tex) · [Exact checks](check_network.py) · [Archive](../network.zip) · [Issue 163](https://github.com/lowrank/gromov-filling-lower-bound/issues/163)

**Theorem 1.1 gives a uniform area bound above 71π²/140, about 5.00530**, for closed nonorientable surfaces of odd Euler genus when each orientation-reversing loop has length at least π. The direct crossing estimate gave π²/2, about 4.93480. The problem allows a larger class of competitors than those obtained by gluing the antipodal boundary of an orientable filling. The [bound for the original orientable problem](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8101492845) remains A > 6.224440020976.

## Where the loss occurs

Pick a point by normalized area and an independent shortest loop from an isotropic law at a [strict closed minimum](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8083920305). Give the loop a weight depending on its distance to the point. The weight stays fixed at all of its crossings.

* Lemma 2.1 bounds the distance quantiles by estimating the area of a neighborhood of each loop. It accounts for the full occupation of the loops contained in the neighborhood.
* Inequality (2.5) keeps the dependence between the weight and the line direction through each point. Every decreasing choice of weight gives equality on the round projective plane with its uniform lines.
* Lemma 3.1 uses isotropy to bound the largest weighted projection at each point. Theorem 3.3 removes the shared center by a positive definite kernel and uses only one scalar distribution. Sixteen rational intervals suffice for Theorem 1.1.
* Proposition 3.4 certifies an upper limit **below 5.05** on the area bounds obtainable by optimizing (3.6) over all bounded nonnegative weights. This restriction applies specifically to (3.6). The sharp directional inequality (2.5) has more information.

## What four loops detect

The [squared sine estimate](https://github.com/lowrank/gromov-filling-lower-bound/issues/163#issuecomment-8127857402) requires a strict excess over 2/3 at a strict closed minimum. Theorems 4.1 and 5.1 detect a failure of the round projective model using four loops with all six crossings present. For signs fixed by a symmetric pair rule, the determinant gap is uniform. When only the six squared sines are retained, every fixed configuration has a positive probability of failure, with no uniform tolerance asserted. The second argument uses the [absence of angular atoms](https://raw.githubusercontent.com/lowrank/gromov-filling-lower-bound/166f684634f164a8a0659e7cf76f9cc65985c2fe/issue-163/noatoms/atomless.pdf).

## Verification

Python 3.10 or newer and SymPy 1.13.3 suffice. From this directory run

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_network.py
~~~

The same checker is attached to the PDF. It verifies the angular polynomial, the tube and scalar calculations, the finite inequalities for both bounds and several matrix identities. It also tests unsigned realizability of six rational squared sines. Supply them in order 12, 13, 14, 23, 24, 34.

~~~python
from fractions import Fraction
from check_network import unsigned_four
print(unsigned_four([Fraction(8, 9)] * 6))  # tetrahedral normals
print(unsigned_four([1] * 6))               # no such four normals
~~~

Run the following to build the PDF with the attachment from source, with latexmk and the TeX packages listed in the preamble installed.

~~~sh
mkdir -p /tmp/loop-pdf
latexmk -pdf -halt-on-error -outdir=/tmp/loop-pdf network.tex
pdfdetach -save 1 -o /tmp/loop-pdf/embedded.py /tmp/loop-pdf/network.pdf
cmp check_network.py /tmp/loop-pdf/embedded.py
~~~

The geometric arguments and the passage to a limiting array are paper proofs. They have no Lean formalization here.
