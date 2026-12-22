# Optimizing the two drifts: a barrier for one certificate, not for R

AI checks only. This is an asymptotic restatement and optimization of one certificate, not the explicit proof in UPPER.md. Write \(c=(2k+1)^{1/3}\), \(s_c=(c-1)/2\), \(y=s-s_c\), \(\alpha=2-3c\), \(f=(k-s)/(2s+1)\). As in the quarter-power argument, with coprime integers \(p,q\), \(q>0\), write \(\theta=\alpha-p/q\). Then
\[
 f(s)-2s^2-(p/q)s=\mathrm{const}+\theta y-\frac{4y^3}{c+2y}.
\]
We optimize a precise version of the single-mesh estimate, including stationary cancellation between the two terms.

## Certificate

Let \(I=[a,b]\) be any real interval, \(J=[a,b+q]\), \(Y=\max_{J}|y|\le\sqrt c\), and \(G(y)=\theta y-4y^3/c\). Require \(\operatorname{osc}_I G=\max_I G-\min_I G\ge1/q\). Put \(D=\max_J |G'|\). The certificate costs
\[
 B=1+Y^2+cqD.
\]
For large \(c\) this proves \(R(k)\ll B\). Indeed the discarded phase is at most \(8Y^4/[c(c-2Y)]\ll Y^2/c\). Some point of \(I\) has the constant plus \(G\) equal to \(j/q\) for an integer \(j\). Round \(s\) up by less than \(q\) to satisfy \(ps\equiv-j\bmod q\), possible by coprimality. The resulting integer is admissible for large \(c\) since \(2s+1=c+O(\sqrt c)\); the distance of \(f\) to the integers is at most \(qD+O(Y^2/c)\). The continuous cost and rounding identity in PROOF.md gives the claim, since \(s+1/2-\kappa=y+O(1)\). In detail, for either sign of \(y\), including \(y<0\), \(x=s+1/2\asymp c\) and the identity there gives \(g-A=(x-\kappa)^2(x+2\kappa)/x-(x-\kappa)-1/4+1/(4x)\ll 1+y^2\). No hypothesis is made on the additive constant.

## Cost for fixed denominator and error

Write \(L=(c/q)^{1/3}\), \(t=L^2/c\), \(B_0=qL^2\). Uniformly for \(q\le c^{1/4}\), \(|\theta|\le1\) and sufficiently large \(c\), the infimum of \(B\) over admissible intervals is, up to absolute factors,

- \(B_0\) if \(|\theta|\le t\);
- \(cq|\theta|\) if \(\theta<-t\);
- if \(\theta>t\), writing \(r=\sqrt{c\theta/12}\), it is
\[
 \min\{cq\theta,\ r^2+\sqrt{cqr}+q^2 r\}.
\]

For the upper bound, \(q\le L\) and \(I=[0,2L]\) always works: the second difference at \(0,L,2L\) is \(-24L^3/c=-24/q\). Its cost is \(O(B_0+cq|\theta|)\), which covers the nonstationary choices. For \(\theta>t\), \(r>L/\sqrt{12}\).

For \(t<\theta\le1\), let \(T=\sqrt{c/(qr)}\). Use \(I=[r,r+T]\): the decrease is \(12rT^2/c+4T^3/c\ge 1/q\). Since \(r\le\sqrt{c/12}\), \(T\le12^{1/4}L\), and \(L\le c^{1/3}\), the enlarged interval is admissible for large \(c\). As \(T+q\ll r\), we have \(Y\ll r\) and \(D\ll r(T+q)/c\). This gives the second cost above.

For the lower bounds write \(w=b-a\). We have \(wD\ge1/q\). On any interval of length \(u\), the range of \(y^2\) has length at least \(u^2/4\), by separating intervals containing zero from those not containing zero. Thus \(D\ge3(w+q)^2/(2c)\). It follows that \(cqD\gg q^3\) and \(D^3\gg1/(cq^2)\), hence \(cqD\gg B_0\). If \(\theta<0\) then \(D\ge|\theta|\). For positive \(\theta\), either \(D\ge\theta/2\), or every point of \(J\) has \(r/\sqrt2<|y|<\sqrt{3/2}\,r\). In the latter case \(Y^2\gg r^2\); \(G'\) varies by \(\gg r(w+q)/c\) since \(J\) is on one side of zero and \(|G''|=24|y|/c\). Hence \(cqD\gg q^2r\) and \(D^2\gg r/(cq)\), proving the lower bound. These lower bounds are valid without any restriction on \(q,\theta\).

## Worst case over actual odd orders

Among the \(Q+1\) fractional parts of \(i\alpha\) for \(0\le i\le Q=\lfloor c^{1/4}\rfloor\), two lie in the same one of \(Q\) equal half-open intervals. Subtraction and fraction reduction give \(1\le q\le Q\), \(q|\theta|\le 1/Q\), hence \(B\ll c^{3/4}\) by the nonstationary choice.

For the converse take the golden ratio conjugate \(\rho=(\sqrt5-1)/2\). Let \(n\) be an odd integer nearest \((m+\rho/3)^3\), \(m\) a large positive integer. Then \(3c=3m+\rho+O(m^{-2})\) by difference of cubes. For all integers \(u,q\), \(q>0\), one has \(|\rho-u/q|\ge1/(4q^2)\): outside distance one this is immediate, and inside use the nonzero integer \(u^2+uq-q^2\) and the distance at most \(1+\sqrt5<4\) to the conjugate root. Consequently \(|\theta|\gg1/q^2\) for every \(q\le c^{1/4}\) and every \(p\). If \(D\ge|\theta|/2\) this forces \(cqD\gg c/q\ge c^{3/4}\). Otherwise \(\theta>0\), and \(r\gg\sqrt c/q\) gives \(\sqrt{cqr}\gg c^{3/4}\). For \(q>c^{1/4}\) the lower bound \(cqD\gg q^3\) suffices.

Thus the worst-case infimum of this two-drift certificate has order \(c^{3/4}\), exponent \(1/4\) in \(k\). On this family the pigeonhole choice necessarily has \(q\asymp c^{1/4}\), \(|\theta|\asymp c^{-1/2}\); then the two drifts are of comparable scale. Other choices can tie through stationary cancellation. The barrier only concerns the stated certificate: it ignores the phase of the target level and uses a maximum derivative for the rounding step. It is not a lower bound for \(R(k)\) and gives no impossibility claim about other arguments.
