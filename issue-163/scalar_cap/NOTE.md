# A6 · The scalar cap required by the mixture theorem

**Imported.** M is [mixture.tex](../probability/mixture.tex).
Use the [A4 data](../modes128/modes128.json.gz)
and its [replay notes](../modes128/README.md).
The filling hypotheses are M §1. The only change proposed here is to
the scalar $\tau$ in M Theorem 4.1, lines 185–209. For both ends
of every cell $k>0$ it requires
$$
 0\le H_b(u)\le U-\tau\quad\text{for every angle }u,\qquad
 \tau\ge0,\qquad \omega\ge d_k U .
$$
Here $H_b=\sum_{j\ \mathrm{odd}}b_j\sin(ju)/\sin u$ with the
continuous values at poles. M Proposition 3.1 and Theorem 4.1
use a finite odd index set $\{1,3,\ldots,2L-1\}$. Their proofs do
not depend on the value 76 used in M's numerical application.
All projections, identities and convex combinations work at $L=128$
with the corresponding dimensions. The two empty rows in cell zero retain
$U=\omega=\tau=0$.

**Proved here.** For one nonempty endpoint write the stored integers
as $(N,w_0,\ldots,w_{L-1})$, $L=128$, $B=2^{50}$. In the notation
of M §5.1, $P_{ij}=w_{|i-j|}$ for $0\le i,j<L$, $U=N/B$ and
$\xi_j=e^{2iju}$. The formula for $b$ telescopes to
$$
 L B\,H_b(u)=\xi^*P\xi
 = Lw_0+2\sum_{j=1}^{L-1}(L-j)w_j T_j(\cos 2u)=:G(\cos 2u),
$$
where $T_j(\cos t)=\cos(jt)$. The original check $P\succeq0$
already gives the lower bound. The [scalar verifier](verify_caps.py)
independently proves it on the entire interval. For any integer $0\le m\le N$ the
single polynomial inequality
$$
              G(x)\le L(N-m)\qquad(-1\le x\le1) \tag{1}
$$
therefore certifies $\tau=m/B$. In particular M does not require
$(N-m)I-P\succeq0$. That matrix inequality implies (1) by testing
the vectors $\xi$, whose squared norm is $L$.

**Proved here, conditional on the A4 checks.** Interpolate the new
$\tau$ affinely in each cell. The two pointwise bounds interpolate
for each fixed angle. M §4, lines 172–183, averages $H_b$ against a
positive measure of mass $1-r$. It is positive since the angular
profile $D$ is 1-Lipschitz and
$|\sin u|+\sin u\,D'(u)\ge0$ almost everywhere. Thus
$0\le m_b+\tau\le U$ for $r<1$, with $m_b$ the normalized average. At $r=1$ use $m_b=0$.
No quantitative density estimate enters. The actual entry is
$l+d_kU-d(U-m_b-\tau)+g$ with $d=(1-r)/r$, so remains between
$l$ and $l+\omega+g$ since $0\le d\le d_k$. All high and low
angular tests, the width, the radial coefficient and the mixture
increment $g$ are unchanged. M Proposition 3.1 and Theorem 4.1
therefore permit replacing the old cap contribution by
$$
 \sum_{k=1}^{227}
 \frac{(R_{k+1}-R_k)
  ((3B-2R_k-R_{k+1})m_{2k}+(3B-R_k-2R_{k+1})m_{2k+1})}{6B^3},
 \qquad R_k=B r_k . \tag{2}
$$
This is the exact integral of $(1-r)\tau$ by linear interpolation.
M Lemma 2.1 gives the area factor $32/\pi$ on the total action.
The A4 “Profile increment” (also called “Cap shift increment”)
is removed from the total. The new term (2) replaces it and is
counted once. The old integral is recomputed only for comparison.

See [CERTIFICATE.md](CERTIFICATE.md) for the Bernstein proof,
integer optimality witnesses and full replay command.
