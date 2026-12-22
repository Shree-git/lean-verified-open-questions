# Fourth-order term of the odd tournament partition maximum cut

For \(n=2k+1\), put \(\kappa=(k/4)^{1/3}\). The four targets in Main establish
\[
 3\kappa^2-\kappa-1/3 < E(k) \le 3\kappa^2-\kappa+268n^{1/4},
 \qquad
 \mathrm{fourTerms}(k)-1/6 < P(n) \le \mathrm{fourTerms}(k)+134n^{1/4}.
\]
Both lower bounds assume \(k\ge1\); both upper bounds assume \(n\ge64^3\). The function fourTerms is exactly the expression in Challenge.lean. The remainder bounds do not assert that the exponent is optimal.

## Modules

- Lemmas.Exact contains the previous exact-formula targets, in particular \(2P(2k+1)=k^2+E(k)\), using Lemmas.Final.
- Lemmas.Fourth.Defs adds kappa and fourTerms to Lemmas.Defs.
- Lemmas.Fourth.Lower proves E_gt_core.
- Lemmas.Fourth.UpperMesh proves the real crossing, drift and integer residue lemmas. UpperPhase in the same namespace handles rational approximation and the rounded phase; Upper converts these to E_le_core.
- Lemmas.Fourth.Assemble converts the exact formula to the two real bounds. Main exports the four target theorems by direct applications.

## Upper proof and differences from UPPER.md

Write \(c^3=n, u^4=c\), and center \(s\) at \(z=(c-1)/2\). After subtracting \(2s^2\), the phase \(n/(2(2s+1))-1/2\) at \(s=z+y\) is a constant plus \((-c-4z)y-4y^3/(c+2y)\). Mathlib's rational Dirichlet theorem gives a reduced slope \(p/q\) with \(q\le u\) and scaled error at most \(1/u\); there is no need to reduce a separate numerator or to prove the estimate for every denominator.

Set \(qL^3=c\). For the phase minus \((p/q)s\), scaled by \(q\), the drift at \(L\) is at most 4 and at \(2L\) at least 16. The second difference forces an integer crossing on one of the two adjacent intervals. Bézout and a ceiling select the required residue class within a forward step of length less than \(q\). Instead of differentiating, the proof bounds the drift increment algebraically by \(108qL^2/c\), giving phase error at most \(109/u\).

The resulting integer approximation can be replaced by zero if negative. The continuous excess costs at most \(48u^3\) and rounding costs at most \(218u^3\). Together these fit the locked allowance \(268u^3=268n^{1/4}\).

## Local checks

The targeted build is `lake build Lemmas Main Challenge`. The files in logs record the build, axiom probe and separate full-type probes. These are prechecks, not substitutes for a clean comparator replay.
