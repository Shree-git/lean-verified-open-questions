# Incomplete quadratic Gauss sums: candidate proofs

Status: AI checks only. PROOF.md gives a proposed proof of all three targets, without a squarefreeness assumption. No formal verification or human review is claimed. The computations are regression checks, not evidence of a theorem beyond their finite ranges.

## Main new statements

Let \(I\) be a bounded interval containing \(L\) integers, with double centre \(D\) the sum of the first and last of these when nonempty. Write \(e(t)=\exp(2\pi i t)\). Empty sums satisfy the length criteria automatically.

Write \(W=2^a n\) with \(n\) positive and odd, \(a\ge0\), and \(Q(k)=uk^2+bk\) with integer coefficients. Both sums below run over \(I\cap\mathbb Z\).

- A. Suppose \((u,W)=1\) and \(\theta\) has order \(P\ge3\) coprime to \(W\). Set \(T=W/2\) if \(a=1\) and \(b\) is odd, or if \(a\ge2\) and \(b\) is even; otherwise set \(T=W\). Then \(\sum_k\theta^k e(Q(k)/W)=0\) exactly when \(PT\mid L\).
- B. Suppose \(b\) is odd and either \(a\ge2,\ (u,W)=1\), or \(a=1,\ (u,n)=1\) with \(u\) even. Let \(d\) be the unique odd residue modulo \(W\) satisfying \(ud+b\equiv W/2\bmod W\). Then \(\sum_k e(Q(k)/W)=0\) exactly when \(W\mid L\) or \(W\mid D-d\).

## Source conjectures

Here \(a,q,u,v,w\) revert to the source notation. T1 and T2 apply to every bounded interval \(I\).

- T1, [Pulido Iniesta, Conjecture conj:13.2](https://arxiv.org/abs/2612.30581v1): for coprime positive \(a,q\), reduced \(u/v\) with \(v\ge2\), let \(w\) be the largest divisor of \(q\) coprime to \(v\). For odd \(w\), excluding \(v=2\) with odd \(q\), the sum of \(e((ak^2\pm (u/v)k)/q)\) over integers in \(I\) vanishes exactly when \(vq\mid L\).
- T2, [Pulido Iniesta, Conjecture conj:13.3](https://arxiv.org/abs/2612.30581v1): for odd positive \(w\) and \((a,w)=1\), the sum of \((-1)^k e(ak^2/w)\) vanishes exactly when \(L\) is even and either \(w\mid L\) or \(w\mid D\).
- T3, [Chamizo, Raboso and Santillán, Conjecture 6.2](https://arxiv.org/abs/2409.06058): for rational \(\Lambda>1\), positive integer \(N_0\), reduced \(a/q\), and \(\Lambda\le q/\gcd(q,2)\), there is a plateau of the density on \([0,1/2]\) exactly when \(2N_0\Lambda\) is an odd integer. In that case there is precisely one.

## Proof map and dependencies

Assertion A classifies twists of coprime order at least three, including even quadratic moduli. Assertion B handles the half-period sign change, including moduli divisible by four. The key repeated-prime step restricts to multiples of \(p\), invokes induction at \(W/p^2\), and adjusts one endpoint by fewer than \(p\) integers. Equal lift coefficients then have every conjugate bounded by \(2/p\), so unit-root coefficients vanish. This permits descent at \(W/p\). The remaining cases in B use a signed interval difference, a Fourier maximum argument for two odd primes and a sparse signed-mass argument for one.

The last section applies A after the Main Lemma reduction for T1 and B for T2. T3 uses both classifications, together with the local criterion for constancy and the existence theorem.

## Limits

AI checks only. No priority claim is made. T3 is conditional on [Pulido Iniesta, lem:8.1, thm:6.2, cor:6.3, thm:6.6 and lem:12.2](https://arxiv.org/abs/2612.30581v1) and [CRS, Proposition 3.2 and Theorem 6.1](https://arxiv.org/abs/2409.06058), as quoted in the source preprint. These results are taken as inputs, not independently re-proved here; PROOF.md recalls the Main Lemma argument and the interval transformation for clarity.

## Reproduction

From the packet directory, compile code/check.cpp with g++ -O3 -std=c++17 -Wall -Wextra code/check.cpp -o check and run ./check with assertions enabled. Compare stdout to logs/check.log. The supplied run recorded zero mismatches in all categories.

- Seven source table rows: direct original exponents, both signs, every start modulo \(q\) and both possible integer counts for real length \(q/\Lambda\).
- T1 and T2: \(1\le q\le300,\ 2\le v\le12\), odd \(w\); distinct pairs \((w,P=vq/w)\) only, split by squarefreeness of \(w\). Order two is T2. T1 covers all admissible coefficients at these denominators via the Main Lemma, translation to remove the linear term and cyclotomic conjugacy to normalize the quadratic unit. T2 likewise normalizes the quadratic unit. Unbounded denominators were not searched numerically.
- A: \(1\le W\le300,\ 3\le P\le12,\ (W,P)=1\). Both linear parities for even \(W\), including the even squarefree cases of thm:11.17. B: every even \(W\le1200\), plus 1260, 1764, 1800, 2700, 3528 and 3600. A unit automorphism normalizes the leading coefficient to 1, or to 2 in B when \(W\equiv2\bmod4\) by normalization modulo \(W/2\) and odd lift. Translation then changes the linear term by multiples of twice that coefficient, reaching every term in its parity class for even \(W\), and every term for odd \(W\). Twist normalization is independent by CRT.
- Each scan tests starts modulo the quadratic modulus and lengths 1 through the product of the two moduli (twist order 1 for B). Shifting a start by the quadratic modulus only multiplies the sum by a constant. The full product block vanishes, so these lengths suffice.

For conductor \(n\), write the exponent vector in CRT coordinates at each \(m=p^e\Vert n\). A primitive root can be split as a product of primitive local roots, with the CRT units absorbed in the choice of each root. Subtract the final entry in each fibre of \(p\) lifts modulo \(m/p\) from every entry in the fibre, using \(\Phi_m\). The surviving power bases tensor to a basis by the degree formula. A seeded integer linear functional respecting all these relations rejects unequal prefix values; every surviving candidate is tested by the full coordinate reduction. Predicted counts are also checked per start. There is no probabilistic acceptance. Here \(n\le3600\) has at most five distinct primes; a weight is bounded by \(1000^5\cdot3600\), with at most 7200 terms in a signed 128-bit prefix. Reduced integer coordinates are bounded by \(3600\cdot2^5\).
