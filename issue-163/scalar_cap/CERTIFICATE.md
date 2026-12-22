# A6 · An exact scalar-cap certificate

**Proved here (certificate format).** For each of the 456 endpoints
in the [pinned A4 input](../modes128/modes128.json.gz), the list
in [caps.json](caps.json) contains either a null (exactly the two
entries of cell zero) or three integers $[m,k,d]$. As in
[NOTE.md](NOTE.md), $m/B$ is the replacement shift, $B=2^{50}$,
$L=128$, $n=L-1=127$. The other integers specify a dyadic
$t_*=k/2^d\in[0,1]$. Let
$$
 G(x)=Lw_0+2\sum_{j=1}^{n}(L-j)w_j T_j(x),
 \qquad P(t)=G(2t-1)/L .
$$
Here $P$ denotes a scalar polynomial, distinct from the Toeplitz
matrix in NOTE. Each nonempty entry claims
$$
 0\le m\le N,\qquad 0\le P(t)\le N-m\quad(0\le t\le1),\qquad
 P(t_*)>N-m-1. \tag{1}
$$
The lower test at one point proves that no larger integer $m$ can
satisfy the upper test for that row. It gives no assertion about
other data, finer rational shifts or the best possible bound after
averaging over angular profiles.

## 1. Exact change of basis

**Proved here.** Use the Bernstein basis
$B_{j,n}(t)=\binom nj t^j(1-t)^{n-j}$, nonnegative with sum one on
the closed unit interval. The identity
$$
 T_i(2t-1)=
    \sum_{h=0}^i (-1)^{i-h}\binom{2i}{2h}t^h(1-t)^{i-h}
$$
is the real part of $(\sqrt t+\mathrm i\sqrt{1-t})^{2i}$.
Multiply by $(t+(1-t))^{n-i}$ and divide the resulting coefficient
of $t^j(1-t)^{n-j}$ by $\binom nj$. This gives
$$
 P(t)=\sum_{j=0}^n\frac{a_j}{D} B_{j,n}(t),\qquad
 D=L\,\operatorname{lcm}_{0\le j\le n}\binom nj .
$$
The integers $a_j$ are computed by the transformation in
[scalar.py](scalar.py), including $L$ on the constant term of
$G$ and $2(L-i)$ on each higher term.

**Proved here (independent basis check).** [verify_caps.py](verify_caps.py)
also evaluates both polynomials at the $n+1$ distinct values
$t=h/n$, $0\le h\le n$. The direct evaluation of $G(x)$ at
$x=u/v$ uses the integers
$$
 C_0=1,\quad C_1=u,\quad C_i=2uC_{i-1}-v^2 C_{i-2}
                    =v^iT_i(u/v).
$$
Thus $G$ can be accumulated with common denominator $v^n$ by
multiplying the previous partial numerator by $v$ at each step.
For $u=2h-n$, $v=n$, the cross-multiplication compares
$D\,n^n G((2h-n)/n)$ with
$L\sum_j a_j\binom nj h^j(n-h)^{n-j}$. Equality at these points
verifies the degree-$n$ identity. The continuous range test is a
separate step.

## 2. Every point of the interval

**Proved here.** On any current interval rescale its coordinate to
$[0,1]$ and suppose the Bernstein numerators are $a_i$ with denominator
$D$. The entire interval passes if each $0\le a_i\le D(N-m)$.
Otherwise split at its midpoint. Starting with $a_i^{(0)}=a_i$ set
$$
 a_i^{(j+1)}=a_i^{(j)}+a_{i+1}^{(j)} .
$$
Both children have denominator $2^nD$. Their numerators at the
$j$-th coefficient from the left of the first child and from the
right of the second child are, respectively,
$$
 2^{n-j}a_0^{(j)},\qquad 2^{n-j}a_{n-j}^{(j)}\qquad(0\le j\le n).
$$
For the left formula, $a_0^{(j)}=\sum_{i=0}^j\binom ji a_i$.
Substitution in the Bernstein sum and
$\binom nj\binom ji=\binom ni\binom{n-i}{j-i}$ give $P(t/2)$
in the current coordinate. Reversing the coefficients gives the right
formula for $P((1+t)/2)$. The calculations use only additions and
integer shifts. There is no rounding.

The verifier begins with $[0,1]$, checks the outer coefficients
on every unresolved interval, verifies that subdivision preserves
the two ends and the shared midpoint, and pushes **both** children.
An unresolved node at the depth limit fails verification. Success
requires an empty stack. By induction the accepted leaves cover all
of $[0,1]$, including $t=0,1$, corresponding to $x=-1,1$.
The sign proof handles the continuous extensions at angular poles.

**Proved here by exact computation.** On the committed packet,
[verify_caps.py](verify_caps.py) checks 454 nonempty rows and both
nulls, with 12153 splits and maximum depth 34. It evaluates each
dyadic witness by the direct recurrence, checking both sides of
$N-m-1<P(t_*)\le N-m$. Its lower polynomial check is redundant
with the original positive matrix test. The full replay retains both.

## 3. Assembly of the action

**Imported.** The geometric implication is M Lemma 2.1, Proposition
3.1 and Theorem 4.1 at the normalization of [NOTE.md](NOTE.md).
For the integer Schur and angular reciprocal checks use M §5 and the
references in the [A4 replay notes](../modes128/README.md).
[verify_a6.py](verify_a6.py) reads the original A4 data, checks the
decompressed SHA-256 and pins the sources of the four imported modules.
It uses the unmodified A4 job builder, original profile verifier,
radial integrator and mixture interval routine. The full replay has
three parts.

* The profile verifier checks the reciprocal polynomials, the low
  and high angular matrices, and both $P_{\rm Toeplitz}\succeq0$ and
  $NI-P_{\rm Toeplitz}\succeq0$ for each nonempty row.
* The radial integration must reproduce the original action and
  supply the corrected radial value. The 228 mixture jobs recompute
  all 3420 interior angular checks as well as the original matrix
  cap shifts. The driver requires 910 angular matrices and 908
  profile matrices.
* The new profile increment is the exact integral (2) of NOTE.
  Independently, Simpson integration gives the same rational because
  $(1-r)\tau$ is quadratic on each cell. The old and new totals are
  computed separately, as $Q_{\rm old}=Q_{\rm rad}+Q_g+Q_{\rm cap,old}$
  and $Q_{\rm new}=Q_{\rm rad}+Q_g+Q_{\rm cap,new}$. The identity
  $Q_{\rm new}=Q_{\rm old}-Q_{\rm cap,old}+Q_{\rm cap,new}$
  documents the replacement. The separate strict comparison checks
  that the replacement is larger.
  Each displayed floor is computed after the rational calculation.
  The printed old threshold is a regression check.

**Proved here (rounding).** With the alternating-arctangent upper
enclosure $\pi_+$ used by A4, for any positive rational total $Q$,
$$
 \frac{32Q}{\pi}>
 \frac{\lfloor10^{12}32Q/\pi_+\rfloor}{10^{12}} .
$$
The full replay requires strict improvement of that displayed threshold
as well as of the unrounded cap contribution. A cap-only run cannot
establish a filling-area bound on its own.

## 4. Reproduction and negative evidence

From this directory use Python 3.10 or newer and the standard library.
The first command is the complete replay. The second checks just the
polynomials and their integration. The third exercises rejection paths.

```sh
nice python3 -B verify_a6.py
nice python3 -B verify_caps.py
nice python3 -B test_caps.py
```

**Proved here (construction).** To reconstruct the packet, supply
a fresh output path to `nice python3 -B make_caps.py NEW_FILE.json`.
The generator tracks the ceiling of the largest sampled value and
the ceiling of the largest Bernstein upper coefficient on each
remaining interval. It splits intervals whose upper ceiling exceeds
the current lower ceiling, updating the witness at each midpoint.
When no interval can improve the ceiling, it subtracts that integer
from $N$. This explains how to find (1). The verifier reconstructs its
own tree and checks the packet without trusting the generator.

**Proved here by computation (negative tests).**
[test_caps.py](test_caps.py) checks an interior
extremum invisible at **all** 128 conversion nodes. In this example
$P(t)=500-(63\cdot159/32)T_2(2t-1)$ exceeds its proposed upper
bound 813 by $1/32$ at $t=1/2$, while the dyadic witness at
$t=129/256$ and the 128 nodes pass the proposed range.
The exact interval test rejects it. Other checks cover violations at
either end, an interior negative value, exhaustion of the subdivision
budget, a corrupted basis coefficient, a perturbed Toeplitz input,
and faults in the shift, witness and record format. A separate
subdivision identity test compares the
subdivided polynomials with direct Chebyshev values. These tests use
no changed copy of the A4 data on disk.
