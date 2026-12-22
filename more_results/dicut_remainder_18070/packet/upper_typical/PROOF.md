# The typical scale by two factorial moments

AI checks only. All estimates below are elementary. The mesh optimization in MESH.md is independent of the counting proof here.

The only integral limit used is convergence of Riemann sums for a continuous function on a compact interval (the truncated parabola on \([-4,4]\), with translated mesh tending to zero). Equivalently, its bounded Lipschitz constant gives error \(O(1/H)\) by comparing each mesh cell with the value at its sample point. All moment integrations are finite sums of integrals at fixed \(m\); no interchange of an infinite limit and an integral, probabilistic limit theorem, or equidistribution theorem is used.

## Notation and continuous comparison

Let \(k\ge1,\ n=2k+1,\ c=n^{1/3},\ \kappa=(k/4)^{1/3},\ A(k)=3\kappa^2-\kappa\), and
\[
 E_s(k)=\min_{t\in\mathbb Z_{\ge0}}(s^2+t+|k-s-(2s+1)t|),\qquad
 R(k)=\min_{s\in\mathbb Z_{\ge0}} E_s(k)-A(k).
\]
Take \(k\) uniformly from the consecutive integers in \(\mathcal K_m=\{k:m^3\le2k+1<(m+1)^3\}\) for an integer \(m\to\infty\); write \(K=|\mathcal K_m|=3m^2/2+O(m)\). All probabilities and expectations in this proof are for that uniform choice.

For \(d=2s+1,\ x=s+1/2,\ f=(k-s)/d,\ g=s^2+f\), each cost equals \(g+(t-f)+d|t-f|\), so \(E_s\ge g\). Expansion yields
\[
 g-A=(x-\kappa)^2(x+2\kappa)/x-(x-\kappa)-1/4+1/(4x)
 \ \ge\ (x-\kappa)^2-(x-\kappa)-1/4 .
\]
In particular \(R\ge-1/2\). For \(s\le k\), let \(b_s=\operatorname{dist}(k-s,d\mathbb Z)\), an integer. Bounding from below for all \(t\), then taking \(t\) nearest to \(f\ge0\), gives
\[
 (1-1/d)b_s\le E_s-g\le(1+1/d)b_s.
\]
Put \(h=s-(m-1)/2\), which runs through a translate of the integers. Since \(2\kappa=c+O(m^{-2})\), we have \(x-\kappa=h+O(1)\). For \(1\le H\le C\sqrt m\) and \(|h|\le 4H\), where \(C\) is any fixed constant, the estimates give
\[
 E_s-A=3h^2+b_s+O_C(H).
 \tag{1}
\]
Indeed \((x+2\kappa)/x=3+O(H/m)\), \(H^3/m\ll_C H\), and \(b_s/d\le1/2\). All these \(s\) are between zero and \(k\) for large \(m\). Conversely \(E_s-A\le H^2\) implies \(|h|\le4H\) for large \(m\), by the quadratic lower bound and \(|x-\kappa-h|\le1\) (the bound \(|x-\kappa|\le 1/2+\sqrt{H^2+1/2}\) suffices).

## Counting lemma for odd moduli

Let \(d,e\) be distinct odd integers within \(O(H)\) of \(m\), \(1\le H\le C\sqrt m\). For arbitrary sets of consecutive residues modulo \(d,e\), allowing wraparound, write \(U_d,U_e\) for membership events and \(w_d,w_e\) for their cardinalities. Then
\[
 \Pr(U_d)=w_d/d+O(w_d/K),\qquad
 \Pr(U_d\cap U_e)=\Pr(U_d)\big(\Pr(U_e)+O(H/m)\big).
 \tag{2}
\]
The first formula follows by counting each residue. For the second, fix one residue modulo \(d\). The admissible \(k\) are \(a+dj\) for consecutive \(j\) starting at zero, in number \(K/d+O(1)=3e/2+O(H)\). Modulo \(e\) the step is \(b=d-e\), a nonzero even integer. Model the desired residues by a half-open real interval of length \(w_e\) with integral endpoints modulo \(e\). In real time \(0\le u<3e/2\), the trajectory \(a+bu\) modulo \(e\) makes exactly \(3|b|/2\) full turns. Its occupation time in the interval is therefore \(3w_e/2\). The preimage consists of \(O(1+|b|)\) intervals, so its count at integer times differs from its length by \(O(1+|b|)\), also for negative \(b\). Adjusting the endpoint to the true number of trials costs \(O(H)\) further times. Dividing by the number of trials gives \(w_e/e+O(H/m)\) uniformly in the fixed residue. Sum over the allowed residues and use the first formula. This proof does not assume that \(d,e\) are coprime.

## The critical window

For fixed \(z>0\), let \(H=\sqrt z\,m^{1/3}\), and let \(X\) count indices \(s\) with \(E_s-A\le H^2\). For \(|h|\le4H\), by (1) the event is sandwiched between the two residue intervals \(b_s\le H^2-3h^2\pm C_1 H\) for an absolute constant \(C_1\) and all sufficiently large \(m\). Negative thresholds mean the empty set. Each such interval has
\[
 w_d=2(H^2-3h^2)_++O(H)
\]
residues, since \(H^2=o(m)\). Here \(u_+=\max(u,0)\). For either sandwich let \(X'\) denote its count and \(p_s\) its individual probabilities. By (2) and \(d=m+2h\),
\[
 \mathbb E X'=\frac{2}{m}\sum_{|h|\le4H}(H^2-3h^2)_++o(1)
 \longrightarrow 2z^{3/2}\int_{-1/\sqrt3}^{1/\sqrt3}(1-3u^2)\,du
 =\lambda:=\frac{8z^{3/2}}{3\sqrt3}.
\]
Indeed the total errors are \(O(H^2/m+H^4/m^2+H^3/K)=o(1)\), and the mesh in \(u=h/H\) is \(1/H\). Also \(\max p_s\ll H^2/m=o(1)\). Summing (2) over ordered distinct pairs yields
\[
 \mathbb E[X'(X'-1)]=(\mathbb E X')^2-\sum_s p_s^2+O((\mathbb E X')H^2/m)\ \longrightarrow\ \lambda^2.
\]
The same two limits hold for \(X\), by monotonicity on nonnegative integers. We do not infer a Poisson law. Since \(R\le H^2\) iff \(X\ge1\), the union bound and Cauchy–Schwarz applied to \(X\mathbf 1_{X\ge1}\) give
\[
 \frac{\lambda}{1+\lambda}\le\liminf_{m\to\infty}\Pr(R\le z m^{2/3})
 \le\limsup_{m\to\infty}\Pr(R\le z m^{2/3})\le\min(1,\lambda).
 \tag{3}
\]
In particular both limiting envelopes are asymptotic to \(\lambda\) as \(z\downarrow0\).

## Uniform tails and moments

For \(1\le H\le\sqrt m\), (1) and the first part of (2) give \(\Pr(R\le H^2)\ll H^3/m\): there are \(O(H)\) choices, each requiring \(b_s\ll H^2\). For the opposite tail take \(m^{1/3}\le H\le\sqrt m\) and count the events \(|h|\le H/4,\ b_s\le H^2/4\) by \(Y_0\). By (1), any such event implies \(R\le H^2\) for large \(m\), since \(3/16+1/4<1\). Here \(1\le H^2/4\le m/4<d/2\) for large \(m\), since \(m^{1/3}\le H\le\sqrt m\) and \(d=m+O(H)\). Each event has probability \(\asymp H^2/m\), so \(\mu=\mathbb E Y_0\asymp H^3/m\). Formula (2) bounds the sum of absolute off-diagonal covariances by \(O(\mu H^2/m)=O(\mu)\). The diagonal sum is at most \(\mu\). On \(Y_0=0\) the squared deviation is \(\mu^2\), whence
\[
 \Pr(R>H^2)\le\Pr(Y_0=0)\ll1/\mu\ll m/H^3.
 \tag{4}
\]
For \(H>\sqrt m\) the event is empty for large \(m\) by choosing \(|h|\le1/2\) in (1) with scale one, since \(b_s\le d/2\). Thus \(W=R_+/m^{2/3}\) satisfies \(\Pr(W>z)\ll z^{-3/2}\) for all \(z\ge1\), and is bounded by \(O(m^{1/12})\) by the explicit proof of the upper exponent \(1/4\) in UPPER.md. For any fixed \(0<p<3/2\), integrate \(p z^{p-1}\Pr(W>z)\) on the positive axis (equivalently integrate up to each of the finitely many values and average). This gives \(\mathbb E W^p=O_p(1)\); (3) at one small fixed \(z>0\) gives a positive lower bound in each shell, for large \(m\). At \(p=3/2\) the same integration gives \(O(\log m)\), not a matching lower bound of logarithmic order.

As \(m\asymp k^{1/3}\) in the shell, the typical exponent is \(2/9\). For any \(\epsilon>0\), the fraction outside \(k^{2/9-\epsilon}\le R(k)\le k^{2/9+\epsilon}\) tends to zero by (3), first choosing fixed small and large \(z\) and then letting \(m\to\infty\). This also holds in natural density: sum over full shells and discard the last incomplete shell, whose relative size is \(O(1/m)\). None of this provides a uniform upper bound of exponent \(2/9+\epsilon\).
