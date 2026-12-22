# Vanishing of quadratically phased interval sums

AI checks only. The references to numbered results are to the indicated labels of [Pulido Iniesta, arXiv:2612.30581v1](https://arxiv.org/abs/2612.30581v1); the two plateau inputs are from [Chamizo, Raboso and Santillán](https://arxiv.org/abs/2409.06058). No computational hypothesis is used.

Write \(e(x)=\exp(2\pi i x)\). We use integer intervals \(I=[A,B]\), with length \(L=B-A+1\) in integers and \(D=A+B\). Empty sums are zero and have length zero. All residue calculations use the actual integers of the interval, which may be negative.

## Two arithmetic assertions

Let \(W=2^a n\), \(n\) odd, and set \(Q(k)=u k^2+b k\). In assertion A take \((u,W)=1\). In assertion B take either \(a\ge2,\ (u,W)=1,\ b\) odd, or \(a=1,\ (u,n)=1,\ u\) even, \(b\) odd. All coefficients are integers.

**A.** Let \(\theta\) have order \(P\ge3\), coprime to \(W\). Define
\[
 T(W)=
 \begin{cases}
 W/2 & a=1,\ b\ {\rm odd},\ \text{or }a\ge2,\ b\ {\rm even},\\
 W & \text{otherwise}.
 \end{cases}
\]
Then \(\sum_{k\in I}\theta^k e(Q(k)/W)=0\) if and only if \(P T(W)\mid L\).

**B.** Under the hypotheses for B, let \(d\) be the unique odd residue modulo \(W\) satisfying \(u d+b\equiv W/2\bmod W\). For \(a=1\) solve first modulo \(n\) and choose the odd lift. Then
\[
 \sum_{k\in I}e(Q(k)/W)=0
 \quad\Longleftrightarrow\quad W\mid L\quad\text{or}\quad W\mid D-d .
\]
Indeed \(Q(d-k)-Q(k)=(d-2k)(ud+b)\) gives opposite terms. Also translation by \(W/2\) negates the phase in B. These prove sufficiency, since \(D\equiv d\) forces even length. In A translation by \(T(W)\) preserves the quadratic phase, as follows by expansion. Thus a block of \(P T(W)\) consecutive terms sums to zero, by geometric summation.

## Cyclotomic tools

For \(p^e\Vert W\), \(p\) odd, put \(w=p^e,\ h=w/p,\ m=W/w\). Split the quadratic phase into its \(w,m\) parts by CRT. The coefficient in the \(w\) part is a unit multiple of \(Q\); the remaining weight is
\[
 V(k)=\theta^k e(\beta Q(k)/m),\qquad \beta w\equiv1\bmod m
\]
(take \(\theta=1\) in B, and omit the \(m\) phase if \(m=1\)). We may translate the interval and phase together to have \(w\mid b\), by solving \(2u t+b\equiv0\bmod w\). The constant phase factor is immaterial. In B, \(d\) changes to \(d-2t\), so \(D-d\) is unchanged and \(w\mid d\) in the new coordinates.

Group the sum by exponent modulo \(w\). If it is zero, the coefficients on the \(p\) lifts of each residue modulo \(h\) are equal. In fact the primitive \(w\)-th root has minimal polynomial \(\Phi_w=\sum_{i=0}^{p-1}X^{ih}\) over the field of the other roots of unity, since their orders are coprime to \(w\) (equivalently use the degree formula for coprime cyclotomic composita). The quotient polynomial has degree below \(h\). It follows that:

- If \(e=1\), all coefficients vanish, since a nonzero scalar times the squares misses a residue. We may delete this prime from the modulus, preserving vanishing. A unit multiplier on \(Q\) in the remaining phase can be removed by a cyclotomic automorphism fixing the twist. In B the centre \(d\) reduces to the corresponding centre modulo \(W/p\), as \(p\) is odd.
- If \(e\ge2\), retain only \(p\mid k\). This is equivalent to retaining the exponent classes divisible by \(p\), including unoccupied classes, a union of entire lift classes, so the restricted sum vanishes. Setting \(k=pj\) gives the same problem at \(W/p^2\) with quadratic coefficient \(u\), linear coefficient \(b/p\), twist \(\theta^p\). In B the reduced centre \(d'\) satisfies \(p d'\equiv d\bmod W/p\): multiply the centre equation by \(p\), use \(W/(2p)\equiv W/2\bmod W/p\), and use oddness when \(a=1\).
- For a unit \(x\bmod w\), the coefficient at its square, up to a fixed unit multiplier, is
\[
 H(x)=\sum_{k\in I,\ k\equiv x\ \mathrm{or}\ -x\bmod w}V(k).
\]
Indeed the only square roots are \(\pm x\) since \(p\) is odd. For \(e\ge2\), \(H\) is constant on \(x+i h\) by the lift rule. For \(e=1\), \(H=0\) even at zero (count zero once).

## Descent by one prime

Prove each assertion by strong induction on \(W\), using this argument whenever \(e\ge2\). Let \(l\) be the number of multiples of \(p\) in \(I\). If \(l>0\) let those endpoints be \(pA',pB'\), so \(A=pA'-s,\ B=pB'+t\) with \(0\le s,t<p\).

In A, induction gives \(P T(W)/p^2\mid l\). In B it gives \(W/p^2\mid l\) or \(A'+B'\equiv d'\bmod W/p^2\). In the length case (including \(l=0\)), replace \(I\) by \(I_0\) with the same start and length \(pl\). It differs at one end by fewer than \(p\) terms, and this new length is a multiple of \(P T(W)/p\) in A or \(W/p\) in B. In the centre case shorten the longer overhang so both equal \(\min(s,t)\). The new centre is \(p(A'+B')\equiv d\bmod W/p\), and again the change at one end has length below \(p\).

For \(p\nmid x\), the sum over \(I_0\) of \(V(k)\) on \(k\equiv\pm x\bmod h\) vanishes. In A each progression has length a multiple of \(P T(m)\); advancing by \(h T(m)\) preserves the quadratic part and multiplies the twist by a primitive \(P\)-th root. In B, in the length case each progression has length a multiple of \(m\), with a full residue cycle giving zero by the half-period sign change. In the centre case reflection in the new centre interchanges the two progressions and negates their weights modulo \(m\).

The change consists of fewer than \(p\le h\) consecutive integers, so each residue class modulo \(h\) occurs at most once. In particular each of \(x,-x\) contributes at most one term. Thus \(pH(x)\), the sum over the lifts for the actual interval, is up to sign a sum of at most two roots of unity. Every conjugate of the algebraic integer \(H(x)\) has modulus at most \(2/p<1\); taking its integral norm proves \(H(x)=0\).

We can now replace the \(w\) phase by the phase of modulus \(w/p\) with the same polynomial \(Q\), keeping the original \(m\) phase. On the units this follows by \(H=0\). On the multiples of \(p\) use the actual progression from \(A'\) to \(B'\): in A its length is a multiple of \(P T(m)p^{e-2}\), so geometric summation applies since the new \(p\)-part has period dividing \(p^{e-2}\) in \(j=k/p\). In B its length is a multiple of \(mp^{e-2}\) in the length case, so shifting \(j\) by \(mp^{e-2}/2\) negates the \(m\) phase and preserves the new \(p\)-part. In the centre case reflection in \(p(A'+B')\) negates the \(m\) phase and preserves the new \(p\)-part, since that centre is zero modulo \(w/p\). Empty progressions cause no issue. Explicitly, write the new phase relative to the CRT factors of \(e(Q(k)/(W/p))\), with unit multipliers \(c_1,c_2\) on the \(w/p,m\) parts respectively. Choose \(c\equiv c_1\bmod w/p,\ c\equiv c_2\bmod m,\ c\equiv1\bmod P\) by CRT (put \(P=1\) in B). Then \(\sigma_c:\zeta\mapsto\zeta^c\) on roots of order dividing \(PW/p\) fixes \(\theta\) and sends the standard phase to the new one. Its inverse resets both multipliers. Induction at \(W/p\) consequently gives
\[
 \text{A: }P T(W)/p\mid L;\qquad
 \text{B: } W/p\mid L\quad\text{or}\quad W/p\mid D-d. \tag{1}
\]
The same conclusions for \(e=1\) follow by deletion. The vanishing of the unit coefficients just proved will also be used before deletion.

## Proof of A

First suppose \(W=2^a\). For \(a=0,1\) this is geometric summation (for \(a=1\), the sign is \((-1)^{(u+b)k}\) and \(P\) is odd). For \(a\ge2,\ b\) even, the two parity subsums separately vanish: the exponent lift relation for \(2^a\) pairs residues differing by \(2^{a-1}\), hence preserves parity, and \(Q(k)\equiv k\bmod2\). On \(k=2j+i\) the new modulus is \(2^{a-2}\), linear coefficient \(ui+b/2\), twist \(\theta^2\). Both counts are multiples of \(P\) by induction and differ by at most one, so are equal. For \(a=2\) their common count is a multiple of \(P\); for \(a\ge3\) one child has full quadratic period \(2^{a-2}\) because the two coefficients have opposite parity. Thus \(P2^{a-1}\mid L\).

For \(a\ge2,\ b\) odd, take \(H_0=W/2\) and \(d\) as in B. For a residue \(x\bmod W\) put \(G(x)=\sum_{k\in I,\ k\equiv x\bmod W}\theta^k\), and \(B_0(x)=G(x)-G(x+H_0)\). The two roots of \(Q(k)=Q(x)\bmod W\) are \(x\) and \(d+H_0-x\): in the product \((k-x)(u(k+x)+b)\) the factors have opposite parity, so one must be divisible by \(W\). Shifting by \(H_0\) adds \(H_0\) to the exponent. The lift relation therefore gives \(B_0(x)=B_0(d-x)\).

Remove full blocks and, if necessary, take the complementary interval in a full block so \(0<L\le P H_0\) in a putative counterexample. For \(x=A+i,\ 0\le i<H_0\), \(B_0(x)=\theta^x\sum_{j=0}^{l_i-1}(-\theta^{H_0})^j\), with \(l_i\) the number in that progression. The ratio has order \(2P\); magnitudes determine counts in \([0,P]\), since equality of \(|1-z^l|\) means the exponents agree up to sign modulo \(2P\). Write \(c_0\in[0,H_0-1]\) for \(d-2A\bmod H_0\); it is odd. If \(L=1\) vanishing is impossible. Otherwise \(i=0,1\) both have positive counts and reflect to \(c_0-i\) with the same counts. The signs from translating by multiples of \(H_0\) are identical for these two comparisons. Cancelling the equal nonzero geometric sums gives \(\theta^{2}=1\), impossible.

If there are at least two distinct odd prime factors in \(W\), take the least common multiple of the two divisibilities in (1). Hence only \(W=2^a p^e\) remains, \(e\ge1\). Put \(w=p^e,\ h=w/p\). In the translated coordinates the coefficients \(H(x)\) vanish for all units modulo \(w\). If \(a=0\), work over the complex numbers. Otherwise reduce the algebraic integers modulo a prime over 2: the \(2\)-power roots become 1 and the twist still has order \(P\), since \(P\) is odd and the factorization of \(X^P-1\) into the \(P\) linear factors stays separable. We obtain in either field
\[
 G(x)+G(-x)=0\quad(p\nmid x),\qquad
 G(x)=\sum_{k\in I,\ k\equiv x\bmod w}\theta^k . \tag{2}
\]
Here the twist symbol also denotes its image. Remove full periods \(Pw\) of this coefficient vector and take complements if needed. If the original \(L\) were not divisible by \(P T(W)\), (1) gives a remaining length \(L_*=jPh\) with \(1\le j\le(p-1)/2\), since \(T(W)/w\) is a power of two. Indeed (1) writes the original length as \(iP h(T(W)/w)\) with \(p\nmid i\). Keep the notation \(G\) for the new interval. Every occupied class has a nonzero sum, since its count is between 1 and \(\lceil jP/p\rceil<P\).

For \(e=1\) we can instead invoke the zero-class coefficient too: either all classes are occupied and the zero class contradicts vanishing, or the interval avoids zero modulo \(p\). In the latter case \(L_*<p\); (2) requires the occupied residues to pair under negation. If the consecutive nonzero residues form a negation-invariant interval, reflection interchanges its endpoints and then each successive pair. The middle two, necessarily adjacent since no residue is fixed, force \(\theta=-1\). The zero-class conclusion is valid also after removing full periods or complementing, as that coefficient sums to zero on a full period.

For \(e\ge2\), consecutive occupied units \(x,x+1\) with neither of the two sums in (2) crossing a boundary give \(G(x+1)=\theta G(x)\) and \(G(-x-1)=\theta^{-1}G(-x)\). This forces \(\theta^2=1\). More explicitly, at most four cyclic edges are bad: those passing the start or the position just after the end of the interval modulo \(w\), or their reflections. If \(L_*<w\), at least \(3h\) consecutive classes are occupied; otherwise all are. For \(p\ge5\) the first \(3h\) occupied classes contain at least \(3h-1-6h/p>4\) unit edges, and for \(p=3,\ e\ge3\) the whole cycle is occupied with \(w/3>4\) unit edges. This proves the contradiction except at \(w=9\).

At \(w=9,\ j=1,\ P\ge4\). All six units are occupied. The six arcs between cyclically successive units have lengths one or two. At most four contain a bad edge, so a good arc of length \(s=1\) or 2 gives \(\theta^{2s}=1\). Only \(P=4\) remains, necessarily in characteristic zero. Counts are 1 or 2, with different geometric magnitudes, so (2) gives equal counts at opposite units. The first representatives in the interval of \(x\) and \(-x\) must therefore have twist ratio \(-1\). Among the three adjacent unit edges at most two cross the start or its reflection. On any remaining edge these two first representatives move by \(+1,-1\), again forcing \(\theta^2=1\). This proves A.

## Proof of B: reductions and the signed box

Write \(m=2^a,\ M=m/2,\ N=W/m\), and \(\delta=D-d\). Let \(G(k)\) count occurrences of \(k\bmod W\) in \(I\), \(B_0(k)=G(k)-G(k+W/2)\), and
\[
 F(k)=B_0(k)-B_0(d-k)=B_0(k)-B_0(k+\delta).
\]
The second equality follows from reflection of the interval about its own centre. We may exchange \(L\) and \(\delta\) modulo \(W\), preserving vanishing: replace the start \(A\) by \(d-A+1\), keeping \(B\) fixed. The segment added or removed is symmetric under \(k\mapsto d-k\), so sums to zero. Choose a sufficiently negative representative for \(d\) to make the new interval nonempty. Its length is \(\delta\) and its double centre minus \(d\) is \(L\).

For the \(m\)-component alone, the lift relation is the signed difference \(G(y)-G(y+m/2)-G(d-y)+G(d-y+m/2)=0\) by the two-root argument in A. At \(m=2\) the equation is twice the difference of the two parity counts, because the phase is a sign. This argument applies unchanged to weighted counts when the weights have orders coprime to \(m\). For \(N=1\) it gives \(F=0\); the Fourier coefficient of \(F\) at frequency 1 is a nonzero factor times \((1-e(L/W))(1-e(-\delta/W))\), by geometric summation. This proves B for powers of two.

For \(N>1\), if neither \(W\mid L\) nor \(W\mid\delta\), (1) leaves at most two distinct odd prime factors: two choices of the same alternative at different primes would already give the conclusion. With one prime \(N=p^e\) we may exchange the parameters so \(W/p\mid L\). With two primes \(N=p^e r^f\) arrange \(W/p\mid L,\ W/r\mid\delta\). Remove full blocks, so \(0<L<W\). For each odd prime factor \(s\) let \(\sigma_s\) act by \(k\mapsto d-k\) on its full prime-power coordinate and by the identity elsewhere. We use the resulting unit-coefficient relations as follows:

1. For \(N=p^e\), on the classes \(2k\not\equiv d\bmod p\),
\[
 F(k)+F(\sigma_p k)=0. \tag{3}
\]
Indeed take the vanished coefficient for the two \(p^e\)-roots (translated back from \(\pm x\)) and apply the signed \(m\)-component difference above. The \(m\)-reflection together with swapping the two roots is precisely \(k\mapsto d-k\).
2. For \(N=p^e r^f\), on classes with \(2k-d\) coprime to \(pr\), the function
\[
 K=F+F\circ\sigma_p+F\circ\sigma_r+F\circ\sigma_p\sigma_r
\]
is invariant under translation by \(W/r\). To see this, first fix the two \(p^e\)-roots, whose weighted sum vanishes. Group the remaining sum by exponent at \(r^f\). The coefficients at a pair of \(r^f\)-roots are unchanged on shifting that coordinate by \(r^{f-1}\) if \(f\ge2\), by the lift relation. If \(f=1\), every coefficient is zero and the comparison holds on all classes, even the fixed point of the reflection (counting it twice just doubles zero). Apply the signed \(m\)-difference to these coefficient equalities. The four choices of odd roots are permuted by simultaneous reflection, giving exactly the claimed relation. When \(e=1\) the initial zero-coefficient argument likewise allows the fixed point counted twice. Thus the assertion holds whenever \(2k-d\) avoids zero modulo the primes of exponent at least two, with no restriction for exponent one.

### Two odd prime factors

Put \(H=W/(2pr)\) and restrict to a progression \(k=k_*+Ht\) with \(2k_*-d\) a unit at primes of exponent at least two (such a choice exists by CRT). Every element of this progression satisfies the required restrictions. Work in \(t\bmod 2pr\). On each such progression \(G\) is a cyclic box of length \(l=L/H\) because \(H\mid L\), and \(F\) is its difference under the half shift \(pr\) and the further difference under the shift \(v=\delta/H\). For any frequency \(s\) coprime to \(2pr\), the modulus of its Fourier sum is
\[
 2\,\frac{|\sin(\pi sl/(2pr))\sin(\pi sv/(2pr))|}{|\sin(\pi s/(2pr))|}\cdot 2 .
\]
Indeed the first factor 2 comes from the half shift and the second from the further difference. The numerator is nonzero since neither parameter is a multiple of \(W\).

Write \(H=M n_0,\ n_0=N/(pr)\), and index progressions by \(k=A+i+Ht,\ 0\le i<H\). On every progression \(G\) is the identical box \([0,l-1]\). The map \(\sigma_p\sigma_r\) sends \(i,t\) to \(i',C_i-t\), with \(0\le i'<H\); indeed it negates increments \(H\) modulo \(N\) and \(H\equiv-H\bmod m\). We have
\[
 i'\equiv i\bmod M,\qquad i+i'+1\equiv0\bmod n_0,\qquad
 H C_i\equiv d-2A-i-i'\bmod N .
\]
The first two conditions determine \(i'\), since \(d-2A=L-1-\delta\) and \(H\) divides both \(L,\delta\). On this progression write \(B(t)\) for the box minus its half translate, so \(B(l-1-t)=B(t)\). Thus \(F(t)=B(t)-B(t+v)\), and
\[
 (F+F\circ\sigma_p\sigma_r)(t)=F(t)-F(t+z_i),\qquad
 z_i=l-1-C_i-v,\qquad M z_i\equiv(i+i'+1)/n_0-M\bmod pr. \tag{4}
\]
Since the reflections are commuting involutions, \(\sigma_r=(\sigma_p\sigma_r)\circ\sigma_p\), so \(K=(F+F\circ\sigma_p\sigma_r)+(F+F\circ\sigma_p\sigma_r)\circ\sigma_p\). In the remaining two terms of \(K\) we apply this same formula on the progression indexed by \(\sigma_p\), say \(j\), with \(t\) replaced by an affine function with slope \(\varepsilon\equiv-1\bmod p,\ \varepsilon\equiv1\bmod r,\ \varepsilon\equiv1\bmod 2\). In fact \(\sigma_p\) acts this way on increments \(H\); also \(\varepsilon^{-1}=\varepsilon\bmod 2pr\).

Invariance of \(K\) under \(W/r\), a shift of \(2p\) steps, forces all primitive Fourier coefficients to vanish. As \(\varepsilon\equiv-1\bmod p,\ \varepsilon\equiv1\bmod r,\ 2r\mid l,\ 2p\mid v\), we have \(\varepsilon l\equiv-l,\ \varepsilon v\equiv v\bmod 2pr\). Equating the magnitudes of the two pairs and cancelling the common nonzero numerators above gives, with \(B_*=2pr\),
\[
 \frac{|\sin(\pi s z_i/B_*)|}{|\sin(\pi s/B_*)|}
 =\frac{|\sin(\pi \varepsilon s z_j/B_*)|}{|\sin(\pi\varepsilon s/B_*)|}
 \qquad ((s,B_*)=1). \tag{5}
\]
For any \(z\not\equiv0,\pm1\bmod B_*\), the left-hand ratio with \(z_i=z\) is maximized precisely at \(s\equiv\pm1\). To see this reduce to \(2\le z\le B_*/2\) by symmetry and write \(x\in[\pi/B_*,\pi/2]\) for the folded angle. On \(0<x<\pi/z\), \(\sin(zx)/\sin x\) decreases strictly: \(t\cot t\) decreases on \((0,\pi)\) by differentiation and \(\sin t\cos t<t\). On \(x\ge\pi/z\) the ratio is at most \(1/\sin(\pi/z)\), strictly smaller than its value at \(\pi/(2z)\). The cases \(z\equiv0,\pm1\) give constants. Thus (5) is impossible as soon as one allowed \(i\) has \(z_i\not\equiv0,\pm1\): the other side is constant or has its maxima at \(\pm\varepsilon\), not \(\pm1\).

Here are explicit choices. If \(M=1\), take \(i=0,\ i'=n_0-1\). Then \(2(A+i)-d\equiv1\bmod n_0\), and \(C_i\) is even by the unchanged parity coordinate. Hence \(z_i\) is odd and divisible by \(pr\), as required. If \(M\ge2\), take \(s_0=1\) unless \(M\equiv\pm1\bmod pr\), in which case take \(s_0=3\) (then \(M\ge14\)). Put
\[
 i+i'=(M+s_0)n_0-1,\qquad
 i-i'=\begin{cases}0& n_0=1,\\ M& n_0>1.\end{cases}
\]
These give integers in \([0,H-1]\): for \(n_0>1\) we have \((M-s_0)n_0\ge M+1\) since \(n_0\ge3\); for \(n_0=1\) use \(s_0<M\). The defining congruences for \(i'\) hold. When \(n_0>1\), \(2(A+i)-d\equiv M\bmod n_0\) is a unit, and otherwise there is no restriction. Equation (4) gives \(M z_i\equiv s_0\bmod pr\), not \(0,\pm M\). This settles the two-prime case.

### One odd prime factor

Now \(N=p^e,\ h=N/p,\ L=2Mjh,\ 1\le j<p\). Fix \(0\le i<M\) and use \(k=A+i+Mt\) with \(t\bmod 2N\). Write \(l=2jh\) and \(B(t)\) for the indicator of \([0,l-1]\) minus its shift by \(N\). Set
\[
 u_i=\lfloor(\delta+i)/M\rfloor,\quad r_i=\delta+i-Mu_i,\quad
 C_i\equiv(d-2A-2i)/M\bmod N,\quad C_i\equiv0\bmod2,
 \qquad v_i=l-1-C_i-u_i .
\]
Here division in the congruence means multiplication by the inverse of \(M\). The reflection \(\sigma_p\) acts by \(t\mapsto C_i-t\). Thus by (3) and the symmetry \(B(l-1-t)=B(t)\),
\[
 U(t)=B(t)-B(t+u_i)-B(t+v_i)+B(t+u_i+v_i)
\]
is supported on \(t\equiv C_i/2\bmod p\); for \(e=1\) it is identically zero by the fixed-point rule. Also
\[
 u_i+v_i\text{ is odd},\qquad Mv_i\equiv i+1+r_i-M\bmod N . \tag{6}
\]

We give the required elementary box lemma. Denote the even and odd members of \(\{u_i,v_i\}\) by \(a_0,b_0\). Then either \(2N\mid a_0\), or
\[
 e\ge2,\qquad p\mid a_0,\qquad b_0\equiv\pm1\bmod 2N. \tag{7}
\]
Indeed \(Y(t)=(-1)^t U(t)\) is \(N\)-periodic by anti-periodicity of \(B\). On the cyclic group modulo \(N\), writing \([x]\) for a unit mass, put
\[
 S=[0]+[-b_0]-[-a_0]-[-a_0-b_0].
\]
Taking the backward difference of \(U\) and multiplying by \((-1)^t\) gives
\[
 Y(t)+Y(t-1)= S(t)-S(t-l).
\]
This follows from the two ends \(0,l\) of the box and their negatives under the half shift; \(l\) is even. If \(e=1\), invariance of \(S\) under \(l\) makes it constant, hence zero. In general \(S=0\) forces \(a_0\equiv0\bmod N\): the two positive masses cannot be invariant under a nontrivial translation of odd prime-power order. By evenness this gives the first alternative.

Suppose \(e\ge2\) and \(S\ne0\). Put \(c=C_i/2\bmod p\). Outside the residues \(c,c+1\), \(S\) is invariant under \(l\), whose orbits have size \(p\) and remain inside a residue modulo \(p\). Since there are at most two positive and two negative masses, it vanishes there. For \(t\equiv c\), the left sides at \(t,t+1\) are identical, so \(S(t)-S(t+1)\) is invariant under \(l\) on this class. Its total there is a multiple of \(p\) and is even (twice the total of \(S\) on \(c\)); its absolute value is at most four. Thus its total is zero. A nonzero invariant difference of total zero would have sum of absolute values at least \(2p>4\), again impossible. Consequently the signed masses occur in identical adjacent pairs starting on \(c\). A cancellation of just one positive with one negative is impossible since the remaining positive mass would have no partner. The two positive masses are therefore adjacent, giving \(b_0\equiv\pm1\bmod N\), hence modulo \(2N\) by oddness. Translation by \(-a_0\) sends their residue set \(\{c,c+1\}\) to itself, forcing \(p\mid a_0\). This proves (7).

Since \(L=2Mjh\) is even, \(D\) is odd and hence \(\delta=D-d\) is even because \(d\) is odd. If \(M=1\), \(u_0=\delta\) is even, and \(v_0\equiv0\bmod N\) by (6), so (7) is impossible and \(2N\mid\delta\). Otherwise \(M\) is even. As \(i\) runs from 0 to \(M-1\), the constant runs of \(u_i\) have even lengths since \(\delta\) is even. On any odd-valued run the even variable \(v_i\) must be divisible by \(p\), but (6) increments \(Mv_i\) by 2 on consecutive indices of that run. Hence there is no odd-valued run. Therefore \(\delta\) is divisible by \(2M\) and \(u_i\) is constant and even. If \(2N\nmid u_i\), (7) requires \(e\ge2\) and every \(v_i\equiv\pm1\bmod N\). Three consecutive indices would give three distinct residues by (6), impossible. For \(M=2\) the two values differ by 1 modulo \(N\), impossible for two signs when \(N\ge9\). We conclude \(2N\mid u_i\), so \(W\mid\delta\). This completes B.

## Applications to the conjectures

### Rational linear term and alternating twist

Here we return to the source notation, so \(a\) is now the leading coefficient and \(u/v\) the rational linear coefficient in lowest terms. For \(v\ge2,\ (a,q)=1\), write \(vq=Pw\) with every prime factor of \(P\) dividing \(v\), and \((v,w)=1\). By the source Main Lemma (label lem:8.1), the original sum vanishes exactly when
\[
 \sum_{k\in I}\zeta_P^k e\big(m(avk^2\pm uk)/w\big)=0,\qquad mP\equiv1\bmod w .
\]
Here \(\zeta_P=e(1/P)\). For clarity, the reduction follows by CRT: the \(P\)-phase exponent is \(g(k)=n(avk^2\pm uk)\bmod P\), with \(nw\equiv1\bmod P\). It is a permutation since \(g(x)-g(y)\) is \(x-y\) times a unit modulo \(P\). It preserves the fibres modulo \(P/p\) up to permutation for every \(p\mid P\) by the same identity. For an array of coefficients on \(\mathbb Z/P\) over \(\mathbb Q(\zeta_w)\), evaluation at \(\zeta_P\) vanishes iff its Fourier coefficients at all unit frequencies vanish, by cyclotomic conjugacy. This is equivalent to its image under \(\prod_{p\mid P}(1-E_p)\) being zero, where \(E_p\) averages over the fibres modulo \(P/p\): on a Fourier character the average keeps precisely frequencies divisible by \(p\). These averages commute with the permutation, proving the reduction.

For odd \(w\), unless \(v=2\) and \(q\) is odd, \(P\ge3\). The quadratic coefficient is a unit modulo \(w\). Assertion A with \(W=w\) gives exactly \(vq\mid L\), proving conjecture conj:13.2. For the alternating sum of thm:9.11 take \(W=2w,\ u_{\mathrm B}=2a,\ b=w\) in B. The odd centre is \(d=w\), hence vanishing means \(2w\mid L\) or \(D\equiv w\bmod 2w\). Since \(L,D\) have opposite parity this is exactly the condition that \(L\) is even and \(w\mid L\) or \(w\mid D\) (with evenness required in both alternatives). This proves conj:13.3.

### Plateaux for all denominators

Assume rational \(\Lambda>1\), positive integer \(N_0\), reduced \(a/q\), and no fragmentation, namely \(\Lambda\le q\) if \(q\) is odd and \(\Lambda\le q/2\) otherwise. We use the following inputs as stated in the source section sec:crs: by [Chamizo, Raboso and Santillán, Proposition 3.2 and Theorem 6.1](https://arxiv.org/abs/2409.06058), at a nonsingular interior point the continuous density is locally constant exactly when one of the two signed sums vanishes; a plateau exists if \(2N_0\Lambda\) is an odd integer. The nonsingular points exclude the finitely many endpoint crossings of the relevant integer grid. A plateau is a positive-length maximal interval of constancy.

With \(0<x<1/2,\ h=q/(2\Lambda)\), the source lemma lem:12.2 rewrites the signed sums, up to nonzero factors, as follows:

- For odd \(q\), use the integers of \([xq-h,xq+h]\), quadratic coefficient \(\tilde a=(4a)^{-1}\bmod q\) and linear term \(\pm N_0\Lambda\), all divided by \(q\). The count is in \([1,q]\).
- For even \(q\), use the integers \(j\) with \(q/2+2j\in[xq-h,xq+h]\), quadratic coefficient \(\tilde a=a^{-1}\bmod q\), linear term \(q/2\pm2N_0\Lambda\), all divided by \(q\). The count is in \([1,q/2]\).

At a nonsingular interior point the count in a transformed interval of real length \(s\) is either \(\lfloor s\rfloor\) or \(\lceil s\rceil\). For odd \(q\), \(1\le s=q/\Lambda<q\) gives \(1\le L\le q\); for even \(q\), \(1\le s=q/(2\Lambda)<q/2\) gives \(1\le L'\le q/2\). At \(\Lambda=q\) and \(\Lambda=q/2\), respectively, \(s=1\) and the count is exactly one. The even formula follows by expansion and oddness of \(\tilde a\).

If \(2N_0\Lambda\) is not an odd integer, let \(v\) be the denominator of the relevant linear term. At \(v=1\) the source integer-linear nonvanishing results apply: thm:6.2 for odd \(q\); for even \(q\) the linear coefficient has parity \(q/2\bmod2\), so cor:6.3 or thm:6.6 applies. At \(v\ge2\) we have \(P\ge3\): \(v=2\) is excluded for odd \(q\), and for even \(q\) it forces \(4\mid P\). Apply the Main Lemma and A. For odd \(q\) the required divisor of the count is \(vq>q\); for even \(q\) it is at least \(vq/2>q/2\). Thus no nonsingular interior point is locally constant, ruling out a plateau.

Suppose now \(z=2N_0\Lambda\) is odd. For odd \(q\), B with \(W=2q,\ u_{\mathrm B}=2\tilde a,\ b=\pm z\) requires the double centre \(D\) to equal the appropriate odd residue \(d\) modulo \(2q\), since the count is below \(2q\). Modulo \(q\) these centres are opposite for opposite signs. The function
\[
 D(x)=\lceil xq-h\rceil+\lfloor xq+h\rfloor
\]
is nondecreasing and takes values in \([0,q]\), since it differs from \(2xq\) by less than one. Of opposite nonzero residues modulo \(q\), exactly one representative in this range is odd; for residue zero only \(q\) is odd.

For even \(q\), take \(W=q\). If \(4\mid q\), the linear coefficient \(q/2\pm z\) is odd and B directly applies. If \(q\equiv2\bmod4\), replace \(\tilde a\) by \(\tilde a+q/2\) and the linear coefficient by \(\pm z\); the difference in phase is integral because \(j^2-j\) is even. This is the \(a=1\) case of B in its own notation. In both cases the odd centre solves \(\tilde a d\equiv\mp z\bmod q\) (use \(d\) odd in the modified equation). The count is below \(q\), so only the centre condition applies. The double centre
\[
 D_J(x)=\left\lceil (xq-h-q/2)/2\right\rceil+
        \left\lfloor (xq+h-q/2)/2\right\rfloor
\]
is nondecreasing, differs from \(xq-q/2\) by less than one and takes values in \([-q/2,0]\). The opposite odd residues have exactly one representative in this range, including the possible coincident residue \(-q/2\).

Thus the nonsingular points of local constancy are precisely the nonsingular points of a single level interval. Existence ensures this interval has positive length. Local constancy between its finitely many singularities and continuity across them give constancy on its closure in \([0,1/2]\). Every plateau lies in that closure by density of its nonsingular interior points; maximality forces equality. This proves Conjecture 6.2 for all \(q\), conditional only on the cited established inputs.
