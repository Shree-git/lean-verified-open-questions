# Uniform upper bound and typical scale for the remainder in odd-order tournament partition cuts

AI checks only. No claim of priority or of a sharp exponent.

## Uniform upper bound

For integers \(k\ge1\), put \(n=2k+1,\ c=n^{1/3},\ \kappa=(k/4)^{1/3}\) and
\[
 E(k)=\min_{s,t\in\mathbb Z_{\ge0}}\{s^2+t+|k-2st-s-t|\},
 \qquad R(k)=E(k)-3\kappa^2+\kappa.
\]
Then
\[
 -1/2\le R(k)\ll k^{1/4}.
\]
For \(c\ge64\), the explicit upper bound is \(R(k)\le268c^{3/4}\). The upper exponent improves \(2/7\) in item 236, Theorem F. The proof of the estimate for the explicit function is independent of the tournament argument. More precisely, for \(c\ge 64\) and each integer \(1\le q\le c^{1/4}\),
\[
 R(k)\le 48(c/q)^{2/3}
     +2c\big(\|3qc\|+108(q/c)^{1/3}\big).
\]
Here \(\|z\|\) denotes distance to the nearest integer. In particular, bounded denominators with \(\|3qc\|=O(c^{-1/3})\) give \(O(k^{2/9})\), not a uniform conclusion at that exponent.

For a tournament on \(n\) vertices maximize, over all partitions into two parts, the smaller of the two directed crossing counts; let \(P(n)\) be the minimum of this maximum over tournaments. Using item 236's identity \(2P(n)=k^2+E(k)\), the consequence is
\[
 P(n)=n^2/8-n/4+1/8+(3/8)(n-1)^{2/3}-(1/4)(n-1)^{1/3}
       +O(n^{1/4}).
\]
The open sentence on the fourth-order term is in [Maximum cuts of tournaments](https://arxiv.org/abs/2612.18070v1). The improvement here concerns the error after that term.

See UPPER.md for the argument, literature notes and reproduction instructions. The maxima in logs/maxima.csv are exhaustive through \(2^{27}-1\) and sampled thereafter, ending at \(10^{12}\). They do not determine the optimal exponent.

## Typical scale: \(k^{2/9}\)

For \(k\) uniform on the consecutive integers with \(m^3\le2k+1<(m+1)^3\), let \(F_m(z)=\Pr(R(k)\le z m^{2/3})\). For each fixed \(z>0\) put \(\lambda=8z^{3/2}/(3\sqrt3)\). Then
\[
 \lambda/(1+\lambda)\le\liminf F_m(z)\le\limsup F_m(z)\le\min(1,\lambda)
 \qquad(m\to\infty).
\]
In fact the number of indices \(s\) meeting that threshold after minimizing over \(t\) has first and second factorial moments converging to \(\lambda,\lambda^2\). Both limiting distribution envelopes have the same leading term at zero. A limiting distribution, let alone a Poisson law for the count, is not asserted.

Uniformly for \(z\ge1\), \(1-F_m(z)\ll z^{-3/2}\). For each fixed \(0<p<3/2\), the mean of \(\max(R,0)^p\) is \(\asymp_p m^{2p/3}\) in each shell, for large \(m\). For every \(\epsilon>0\), the set \(k^{2/9-\epsilon}\le R(k)\le k^{2/9+\epsilon}\) has natural density one. See PROOF.md.

## Uniform gap and the method's worst case

The infimum of exponents \(\gamma\) for which \(R(k)=O(k^\gamma)\) lies in \([2/9,1/4]\). The lower bound follows already from the distribution estimate: at sufficiently small fixed \(z>0\), a positive fraction in every large shell exceeds \(z m^{2/3}\). UPPER.md proves the explicit upper bound. MESH.md optimizes one precise certificate using both the linear and cubic drift. It allows a stationary interval away from the inflection point. Its worst-case cost is still \(\asymp c^{3/4}\); that is a lower bound on this certificate only.

At a critical slope one may take \(3c\) near \(3m+(\sqrt5-1)/2\). The pigeonhole denominator is then of size \(c^{1/4}\) and the slope error of size \(c^{-1/2}\). NUMERICS.md tests this configuration. The data do not settle the uniform gap.

A companion note gives an infinitely-often lower bound of exponent \(2/9\) on an explicit family and proves the sharp lower constant \(\inf_{k\ge1}R(k)=-1/3\), not attained.
