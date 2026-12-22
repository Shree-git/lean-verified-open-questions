# PROOF: exact value of the partition max-cut P(n) of tournaments for every odd n

AI checks only; not Lean-verified; no priority claim. The author (an AI system), 20 Dec 2026. Version v1.3 (changes from v1.0 listed in REVISIONS.md). The packet is self-contained: Appendix A proves Lemma A and Appendix B the balancing lemma.
Source: Kawarabayashi, Picasarri-Arrieta and Zu, "Maximum cuts of tournaments", arXiv 2612.18070v1 (line numbers refer to its main.tex). Definitions are those of STATEMENT.md (source lines 572-580).

## Theorem

For every odd n = 2k + 1,

  P(n) = (k² + E(k))/2,   E(k) = min over integers s, t ≥ 0 of  s² + t + |k − 2st − s − t|.

Equivalently, with k − s = (2s+1)q_s + r_s, 0 ≤ r_s ≤ 2s:  E(k) = min_{0≤s≤k} [ s² + q_s + min(r_s, 2s+2−r_s) ]  (for fixed s the best t is q_s or q_s + 1, since moving t by one changes |·| by 2s+1 ≥ 1; values s > k cost more than s² > k ≥ the s = 0 value k). Also E ≡ k (mod 2), since s² + t + |k−2st−s−t| ≡ s + t + k − s − t.

Corollary (fourth-order term). With κ = (k/4)^{1/3} = (n−1)^{1/3}/2 and θ_k := (E(k) − 3κ² + κ)/κ,

  −1/(2κ) ≤ θ_k for all k ≥ 1,  and  θ_k ≤ 15·n^{−1/21} for n ≥ 6²¹ (Theorem F, Section 8);  so θ_k → 0.

Since P(n) = n²/8 − n/4 + 1/8 + (3/8)(n−1)^{2/3} − (1/4)(n−1)^{1/3} + θ_k κ/2 exactly, θ_k κ/2 ≥ −1/4, and θ_k κ/2 ≤ (15/u)(c/4) = (15/4)n^{2/7} (u = n^{1/21}, c = n^{1/3} ≥ 2κ),

  −1/4 ≤ P(n) − [n²/8 − n/4 + 1/8 + (3/8)(n−1)^{2/3} − (1/4)(n−1)^{1/3}] ≤ (15/4)·n^{2/7}  (n ≥ 6²¹),

hence P(n) = n²/8 − n/4 + (3/8) n^{2/3} − (1/4) n^{1/3} + O(n^{2/7}) for odd n. The coefficient of n^{1/3} is −1/4, which settles the fourth-order term asked about in the source's open sentence (line 674) for odd n; the exact formula above gives P(n) itself for every odd n.

Scope of the proof: Section 2 (upper bound) is uniform. The lower bound is: analytic for k ≥ 32 000 (Section 6); the same lemmas plus an exact rational check of their numeric hypotheses for 101 ≤ k ≤ 33 000 (code/conds5.py); the same structure lemmas plus an exhaustion of group summaries for 2 ≤ k ≤ 100 (code/exhaust.cpp); and, independently of all of this, brute force for n ≤ 25 (STATEMENT.md; P(25) = 75 ≠ B(25) = 74 is the first order where partition and bisection differ). k = 1 (n = 3) is the brute-force case only.

## 1. Reduction

For a tournament T on V, |V| = n = 2k+1, put z(v) = d⁺(v) − k and S(X) = Σ_{v∈X} z(v). Summing d⁺ − d⁻ = 2z over X cancels internal arcs, so e(X,Y) − e(Y,X) = 2S(X) (Y = V∖X), and e(X,Y) + e(Y,X) = |X|(n − |X|). Hence

  2·min(e(X,Y), e(Y,X)) = |X|(n−|X|) − 2|S(X)|,   S(V∖X) = −S(X).

For |X| = k − h or k + 1 + h (h ≥ 0), |X|(n−|X|) = k(k+1) − h(h+1). Every 2C_T(X) is even.

Counterexample hypothesis. Put D = E − 2. Every 2C_T(X) is even and k² + E is even (E ≡ k), so P(T) < (k² + E)/2 forces 2P(T) ≤ k² + E − 2 = k² + D, i.e.

  (H)  |S(X)| ≥ ν_h := (k − D_h)/2  for every X with |X| ∈ {k−h, k+1+h},  where D_h = D + h² + h.

The lower bound means: no tournament satisfies (H).

## 2. Upper bound (uniform)

Fix a minimizer (s,t) and put ℓ = k − 2st − s − t, σ = sign (σ = +1 if ℓ ≥ 0, else −1), e = |ℓ|; so E = s² + t + e and λ := k − s = (2s+1)t + σe.

Minimizers can be taken with e ≤ s and t ≥ 1 when σ = −1: if ℓ = −e < 0 with e ≥ s+1, then t ≥ 1 (t = 0 forces ℓ = k − s ≥ 0), and (s, t−1) has ℓ + 2s + 1 = 2s+1−e, cost change −1 + |2s+1−e| − e < 0 because both 2s+1−e ≤ s < e+1 and e−2s−1 < e+1. So 2e ≤ 2s ≤ (2s+1)t in that case.

Construction (for σ = +1 it is the source's 𝒯(s,t,ℓ), Lemma 15 line 835, Lemma 16(ii) line 949; σ = −1 is the variant used for the bisection problem in the public folder cuts_all_18070). W: a regular tournament on a = 2s+1 vertices (i → i+1, …, i+s mod a). R: a regular tournament on 2λ+1 vertices minus one vertex v; its out-neighbours X_R of v keep internal out-degree λ, its in-neighbours Y_R have λ − 1; |X_R| = |Y_R| = λ. Select (2s+1)t vertices of R: all but e of X_R (σ = +1), or all of X_R plus e of Y_R (σ = −1; possible since 2e ≤ (2s+1)t). Split them into a groups of t; each W-vertex beats exactly its group, all other W–R arcs point into W. Out-degrees: W-vertices s + t; R-vertices k + s, except e of them k + s + σ. Centered: z = s + t − k on W, z = s on R except e entries s + σ.

Bound. Let |X| = k − h (0 ≤ h ≤ k), i = |X ∩ W|, j = number of exceptional vertices in X (0 ≤ j ≤ e). Then S(X) = (k−h)s − i(k−t) + σj, nonincreasing in i.
- i ≤ s: S ≥ st − hs − [σ=−1]e.
- i ≥ s+1: S ≤ −st − s − hs + σ(j − e) ≤ −(st + s + hs − [σ=−1]e) ≤ 0 (e ≤ s).
Using k = 2st + s + t + σe, the requirement 2|S| ≥ k − s² − t − e − h² − h (i.e. 2C_T(X) ≤ k² + E) reduces in the first case to (s−h)² − (s−h) ≥ 0 and in the second to s + s² + h² + h + 2hs ≥ 0 (after cancelling the same e-terms). Both hold for integers. Complements cover |X| ≥ k+1. Hence P(T) ≤ (k² + E)/2.

Check: code/verify_upper.py builds the adjacency matrix for every odd n ≤ 201, asserts it is a tournament, and computes P(T) exactly from its out-degrees by an all-sizes subset-sum DP: 2P(T) = k² + E for all 100 orders (14 of them use σ = −1). Output code/upper201.out.

## 3. Level-0 structure (Lemma A)

This is the gap/sign argument used for the bisection problem (public folder cuts_all_18070, NOTE.md, sections "The dummy zero and the gaps" and "Signs of the central layers"); a self-contained proof with D free is in Appendix A. It uses only k ≥ 2D + 1, D ≥ 0 and (H) at h = 0. Write B = 2ν_0 = k − D.

Lemma A. Assume D ≥ 0, k ≥ 2D+1 and (H) for h = 0. After possibly reversing all arcs (this negates every S and preserves (H) and P(T)), V = L ⊔ M ⊔ J with a = |L|, b = |J|, m = |M| and:
- (A1) every v ∈ L has d⁺(v) ≤ D; every v ∈ J has d⁻(v) ≤ D; hence a(a−1)/2 ≤ Σ_L d⁺ ≤ aD, b(b−1)/2 ≤ Σ_J d⁻ ≤ bD, and a, b ≤ 2D+1.
- (A2) a = b + 2s + 1 for an integer s ≥ 0, so 2s + b ≤ 2D and m = 2(k − s − b).
- (A3) every middle score satisfies z ≥ −D; if b > 0, also z ≤ D.
- (A4) with index(X) = |X∩L| − |X∩J|: every X with |X| ∈ {k, k+1} has S(X) ≥ ν_0 if index(X) = s, and S(X) ≤ −ν_0 if index(X) = s+1.

Proof sketch (full proof in Appendix A). Append a dummy score 0 to the 2k+1 scores and choose k+1 of the 2k+2 positions: chosen dummy ↔ real k-set, otherwise real (k+1)-set; every sum lies outside (−ν_0, ν_0), and complementation negates it. Sort the augmented list and break it at every adjacent difference ≥ B. Inside a block, adjacent interchanges change a sum by < B = 2ν_0 and so preserve its sign; sliding shows the sign depends only on the block counts; with no break complementation gives a contradiction. Scores lie in [−k, k] and the dummy sits at 0, so every gap lies in [−k,0] or [0,k]; two breaks on one side would require 2B ≤ k, impossible since 2B = 2k − 2D ≥ k + 1 (as k ≥ 2D + 1). Reverse so that a lone break is below 0, or with two breaks the low block is at least as large. The block above the low break contains 0, so low scores are ≤ −B, i.e. d⁺ ≤ D; symmetrically high scores ≥ B; internal arcs give (A1). Each middle exceeds every low score by ≥ B, so z ≥ −k + B = −D, and in the two-break case z ≤ k − B = D (A3). The parity/sign analysis (one break: counts j ↦ sign constant, a odd by complementation, monotone exchanges; two breaks: profiles (s+q, k+1−s−2q, q) connected by exchanging {dummy, one middle} for {low, high}, a change of absolute value ≤ D < B) gives (A2) and (A4) at index s and s+1 for both real sizes. ∎

## 4. Layers h ≥ 1 (Lemma B)

Lemma B. In the situation of Lemma A let h ≥ 1 with
- (B1) k > D + D_h, and
- (B2) if b = 0: (k − s)(k − D_h) > (s+1)k; if b > 0: k ≥ s + 2b,
and assume (H). Then every X with k − h ≤ |X| ≤ k + 1 + h satisfies S(X) ≥ ν_h if index(X) = s, and S(X) ≤ −ν_h if index(X) = s+1.

Proof. The index-(s+1) statement follows from the index-s one by complementation (index(V∖X) = a − b − index(X), sizes k−h…k+1+h are closed under complement). Call a middle good if z < 2ν_h. By (A3) and (B1), every good middle has |z| < 2ν_h (since D < k − D_h = 2ν_h). If b > 0 all middles are good. If b = 0, fewer than k − s middles are bad: otherwise s+1 lows (z ≥ −k) and k − s bad middles form a (k+1)-set of index s+1 with S ≥ −(s+1)k + (k−s)(k−D_h) > 0, against (A4).

Let |X| = k − g, 1 ≤ g ≤ h, index s, with q = |X∩J|; X has c = k−g−s−2q middles, so M∖X has k − s − 2b + g + 2q members, of which at least g are good (b > 0: all good and k ≥ s + 2b; b = 0: at most k−s−1 bad). If S(X) < 0 then S(X) ≤ −ν_g. Add g good middles one at a time: each intermediate set has size k − g' with g' < g, so |S| ≥ ν_{g'} ≥ ν_h, and each step changes S by less than 2ν_h, so S stays ≤ −ν_h. The final k-set has index s and S < 0, against (A4). For |X| = k+1+g, X contains c = k+1+g−s−2q middles, at least g of them good (b > 0: all good and c ≥ k+1+g−s−2b ≥ g+1; b = 0: q = 0 and at least c − (k−s−1) = g + 2 are good); remove g good middles one at a time and conclude the same way at size k+1. Hence S(X) ≥ ν_g ≥ ν_h. ∎

## 5. The main argument

Notation: λ_1 ≤ … ≤ λ_a the low out-degrees, l their mean; l ≥ (a−1)/2 = s + b/2 by internal arcs, l ≤ D. Middle scores sorted z_1 ≤ … ≤ z_m; β(c) = z_1 + … + z_c, τ(c) = z_{m−c+1} + … + z_m. The s smallest lows have out-degree sum ≤ s·l and ≤ s·λ_{s+1}; the s+1 largest have sum ≥ (s+1)l and ≥ (s+1)λ_{s+1} (as a ≥ 2s+1). With level-h sets "s smallest lows + bottom c middles" (size s+c, index s) and "s+1 largest lows + top c' middles" (index s+1), Lemma B (or (A4) for h = 0) gives, whenever the sizes lie in [k−h, k+1+h] and c, c' ≤ m:

  (i)  β(c) ≥ ν_h + s(k − l),      (ii)  τ(c') ≤ (s+1)(k − l) − ν_h,

and the same with l replaced by j := λ_{s+1}.

Lemma C (a priori bound on s). If Lemma B holds at level h ≥ 1 and k ≥ s + 2b + h, then 2hs ≤ D + h², i.e. s ≤ ⌊(D+h²)/(2h)⌋.
Proof. Take c = k − s − h, c' = k − s + h. Here c ≥ 1 (directly: (B1) and s ≤ D give k − s − h > 2D + h² − s ≥ 0), c' ≥ c, and c' ≤ m = 2(k − s − b) by k ≥ s + 2b + h. Mean of the bottom c ≤ mean of the top c', so with (i),(ii):
(k−s+h)(ν_h + s(k−l)) ≤ (k−s−h)((s+1)(k−l) − ν_h), i.e. (k−s)(k−D_h) ≤ (k−l)(k − s − h(2s+1)). The left side is positive, so the last factor is positive and the right side is ≤ k(k − s − h(2s+1)). Rearranging, kh(2s+1) ≤ (k−s)D_h ≤ kD_h. ∎

Lemma D (bound on l). If s ≥ 1, Lemma B holds at level s, k ≥ 2s + 2b for the actual b (given by (N0), Section 6) and k − 2s² − 2s > 0, then l ≤ l*(s) := k − (k−s)(k−D_s)/(k−2s²−2s) = [k(D−s²) − sD_s]/(k−2s²−2s). Consequently b ≤ 2(l* − s).
Proof. The displayed inequality of Lemma C with h = s. ∎

Lemma E (integrality). Let h = s (for s = 0 use (A4) directly), Lemma B at level s, k ≥ 2s + 2b, p := k − 2s, and set U = β(p)/p, V = τ(k)/k. Assume

  (U)  2s(s+1) + ((k−2s−2b)/k)·((s+1)l + ν_s) > D_s − l,
  (V)  (s ≥ 1)  (k−2b)·W − (k−2s−2b)(s−1) > D_s − l,  W := (ν_s + s(k−l))/p.

Then U ≤ s ≤ V (for s = 0 only U ≤ 0 is claimed). The lists are nonempty: p ≥ 1 (for s ≥ 1, k > D + D_s ≥ s² + s ≥ 2s; for s = 0, p = k), and k ≤ m by k ≥ 2s + 2b.
Proof. From (i) with c = p and (ii) with c' = k (sizes k−s and k+1+s): Δ := τ(k) − β(p) ≤ (k−l) − 2ν_s = D_s − l. As m − k = p − 2b ≤ p, Δ = (z_{p+1}+…+z_m) − (z_1+…+z_{m−k}), with k − 2b and p − 2b terms.
If U > s, then z_p ≥ s+1 by integrality, so the first part is ≥ (k−2b)(s+1); the second is ≤ (p−2b)U (a prefix of the bottom p). Also kU ≤ τ(k) (bottom-p mean ≤ top-k mean), so by (ii) U ≤ (s+1) − ((s+1)l + ν_s)/k. Substituting (the coefficient of U is −(p−2b) ≤ 0): Δ ≥ 2s(s+1) + ((k−2s−2b)/k)((s+1)l + ν_s) > D_s − l by (U), a contradiction.
If V < s, then z_{m−k+1} ≤ s−1, so the second part is ≤ (p−2b)(s−1); the first part is ≥ (k−2b)V (a suffix of the top k), and V ≥ U ≥ W by (i). So Δ ≥ (k−2b)W − (k−2s−2b)(s−1) > D_s − l by (V), a contradiction. ∎

Conclusion. Assume (H) and that the hypotheses of Lemmas A–E hold. Using j = λ_{s+1} in (i),(ii) at level s with c = p, c' = k, and U ≤ s ≤ V, t := j − s:
- 2ν_s ≤ 2(sj − 2s²) = 2(st − s²) (from β(p) ≤ ps), so s = 0 is impossible (ν_0 > 0 ≤ 0) and t > s ≥ 1 otherwise;
- 2ν_s ≤ 2((s+1)(k−j) − ks) = 2(k − j − st − s²) (from τ(k) ≥ ks).
With 2ν_s = k − D − s² − s these give D ≥ s² + t + |k − 2st − s − t| ≥ E = D + 2, a contradiction. Hence (H) fails and P(n) ≥ (k² + E)/2.

## 6. The numeric hypotheses, and k ≥ 32 000

The proof of Section 5 needs, for the given k with D = E(k) − 2 ≥ 0, the following, checked in this order. The order matters: before Lemma D is applied, the only bound on the actual b is 2s + b ≤ 2D (A2); b ≤ b* and the exclusion of s by l* < s are consequences of Lemma D, so every hypothesis of Lemmas B and D at level s is checked first.
- (N1) k ≥ 2D + 1 (Lemma A).
- (N0) k ≥ 4D. As 2s + b ≤ 2D, this gives for the actual b: k ≥ s + 2b (the b > 0 clause of (B2) at every level) and k ≥ 2s + 2b (needed by Lemmas D and E: c' = k ≤ m, and k ≥ s + 2b + h at h = s in Lemma C).
- (N2) a value s* with s ≤ s* for every possible s: s* = min over h ≥ 1 with k > 2D + h² + h, k ≥ 4D + h and (k−D)(k−D_h) > (D+1)k of ⌊(D+h²)/(2h)⌋, or s* = D. (These make (B1),(B2) and k ≥ s + 2b + h hold for every s ≤ D, b with 2s + b ≤ 2D, since then s + 2b ≤ 4D − 3s; Lemma C applies. In 101 ≤ k ≤ 33 000 the fallback s* = D never occurs.)
- (N3) for each 0 ≤ s ≤ s*, before l* is used: k > D + D_s and (k−s)(k−D_s) > (s+1)k (with (N0): Lemma B at level s for the actual b), and k − 2s² − 2s > 0.
- Remark (observed in independent review; checked here). In fact (N3) follows from (N0), k − 2s² − 2s > 0 and k ≥ 101: then D ≤ k/4 and s² + s < k/2, so D_s < 3k/4 and D + D_s < k; and k > 2s² + 2s ≥ 5s + 4 for s ≥ 3, while 5s + 4 ≤ 14 < k for s ≤ 2, so (k−s)(k−D_s) > (k−s)k/4 ≥ (s+1)k. The checker tests (N3) directly anyway.
- Only then: l* = D if s = 0, else l* = min(D, l*(s)) (Lemma D); skip s if l* < s; b* = min(2D − 2s, ⌊2(l* − s)⌋).
- (N5)/(N6) (U) and (V) for all integers 0 ≤ b ≤ b* and all real l ∈ [s + b/2, l*]. Both sides are linear in l for fixed b and bilinear in (b,l), so it suffices to test l at the two endpoints for every b (or the four corners of [0,b*] × [s,l*]).

code/conds5.py checks exactly these, in this order, with exact rationals. Output: all 101 ≤ k ≤ 33 000 pass (conds5_101_20000.out, conds5_20001_33000.out; the outputs also count the (k, s) pairs skipped by l* < s after (N3) passed). They fail for 56 values of 2 ≤ k ≤ 100 (mostly at (N0)), which is why the exhaustion below is used there. (The v1.0 checker, conds4.py, not included here, skipped l* < s before testing Lemma B at level s; the repaired order passes as well.)

Analytic range k ≥ 32 000 (κ = (k/4)^{1/3} ≥ 20, k = 4κ³).
- D bound: s = ⌈κ⌉ gives E ≤ s² + (k−s)/(2s+1) + s + 1 < (κ+1)² + κ + 2 + k/(2κ) = 3κ² + 3κ + 3, so D < 3κ² + 3κ + 1 ≤ 3.2κ²; also D ≥ 3κ² − κ − 5/2 > 0 (Section 8).
- (N1) and (N0) are clear (4D ≤ 12.8κ² < 4κ³ = k). (N2) with h₁ = ⌈√D⌉ ≤ 1.79κ + 1 ≤ 1.84κ: D_{h₁} ≤ 6.7κ², all three conditions hold (e.g. (k−D)(k−D_{h₁}) ≥ 3.84κ³·3.66κ³ > 3.21κ²·4κ³), and (D + h₁²)/(2h₁) = (D/h₁ + h₁)/2 ≤ √D + 1/2, so s* ≤ 1.82κ.
- For s ≤ 1.82κ: s² + s ≤ 3.42κ², D_s ≤ 6.62κ², k − 2s² − 2s ≥ 4κ³ − 6.84κ² > 0 and k/(k−2s²−2s) ≤ 1.094; (N3) holds: k > D + D_s as 9.82κ² < 4κ³, and (k−s)(k−D_s) ≥ (4κ³ − 1.82κ)(4κ³ − 6.62κ²) > (1.82κ + 1)·4κ³.
- (U): the coefficient of l is positive, so it suffices that ((k−2s−2b)/k)ν_s > D − s² − s; here (k−2s−2b)/k ≥ 0.79 and ν_s ≥ 1.83κ³, so the left side is ≥ 1.44κ³ > 3.2κ².
- (V): expanding, LHS − RHS = ν_s + k − (s−1)l − D − s² − s + (2s+2b)(s−1) + (2s−2b)W. Here 0 ≤ W ≤ s+1 (as 2s(s+1) ≤ k/2), so (2s−2b)W ≥ −2b(s+1) and (2s+2b)(s−1) + (2s−2b)W ≥ −4b ≥ −8D. Thus LHS − RHS ≥ (3/2)(k − D_s) − 8D − s·l* ≥ 6κ³ − 35.6κ² − s·l*. And s·l* ≤ s(D − s²)·k/(k−2s²−2s) ≤ 2(D/3)^{3/2}·1.094 ≤ 2.42κ³ (2(3.2/3)^{3/2}·1.094 = 2.4104), while 35.6κ² ≤ 1.78κ³. So LHS − RHS ≥ (6 − 1.78 − 2.42)κ³ = 1.8κ³ > 0.
So the hypotheses hold for all k ≥ 32 000, overlapping the computed range.

## 7. Residual orders 2 ≤ k ≤ 100 (summary exhaustion)

Here (N1) holds for every k (checked; no PRECOND_FAIL), so Lemma A applies. code/exhaust.cpp enumerates, for each k, every summary (a, b, L₀ = Σ_L d⁺, H₀ = Σ_J d⁻) with 1 ≤ a ≤ 2D+1, 0 ≤ b < a, a − b odd, a(a−1)/2 ≤ L₀ ≤ aD, b(b−1)/2 ≤ H₀ ≤ bD; s = (a−b−1)/2, m = n − a − b, middle sum M₀ = (a−b)k − L₀ + H₀. For the tuple it takes H = the largest h with (B1),(B2) for all levels up to h (H = 0 if b > 0 and k < s + 2b). For each 0 ≤ h ≤ H, size x ∈ {k−h, k+1+h} and q with 0 ≤ q ≤ b, s+q ≤ a, 0 ≤ c = x − s − 2q ≤ m, the least S over index-s sets with this profile is at most

  Z = −sk + f(a, L₀, s+q) + f(b, H₀, b−q) − H₀ + f(m, M₀, c),

where f(r, A, t) = tv + max(0, t − r + u), A = rv + u, 0 ≤ u < r, bounds the sum of the t smallest entries of any integer list of length r and sum A (balancing lemma, Appendix B). Lemma B (or (A4) for h = 0) requires Z ≥ ν_h; the tuple is excluded when 2Z < k − D_h. Output code/exhaust100.out: every tuple is excluded for every 2 ≤ k ≤ 100 (k = 100: 14 577 124 tuples; maxh, the largest level at which some tuple is first excluded, is 2). Together with Section 6 this covers all k ≥ 2.

## 8. Asymptotics of E

Lower bound. For real s ≥ 0, ψ(s) = s² + (k−s)/(2s+1) ≤ the s-term of E (q ≥ (k−s−r)/(2s+1) and min(r, 2s+2−r) ≥ r/(2s+1)). With x = s + 1/2, ψ = x² + k/(2x) − x − 1/4 + 1/(4x) ≥ F(x) − x − 1/4, F(x) = x² + 2κ³/x, and F(x) − 3κ² = (x−κ)²(x+2κ)/x ≥ (x−κ)². Hence E ≥ 3κ² + (x−κ)² − (x−κ) − κ − 1/4 ≥ 3κ² − κ − 1/2.
Crude upper bound. Take s the nearest integer to κ − 1/2 (|x − κ| ≤ 1/2): E ≤ ψ(s) + s + 1 ≤ 3κ² + (x−κ)²(x+2κ)/x − x − 1/4 + 1/(4x) + x + 1/2 ≤ 3κ² + 1 + O(1/κ). This gives only θ_k ≤ 1 + O(1/κ); Theorem F below gives θ_k → 0.

Example near the lower end: s = m, t = 2m(m+1), ℓ = 0 gives k = 4m³ + 6m² + 3m (n = (2m+1)³), κ³ = (m + 1/2)³ − 1/8, so 3κ² − κ = 3m² + 2m + 1/4 + O(1/m) and E ≤ 3m² + 2m = 3κ² − κ − 1/4 + O(1/m); θ_k ≤ −1/(4κ) + O(1/κ²).

Theorem F. Let n = 2k + 1 ≥ 6²¹ and u := n^{1/21} (≥ 6). Then θ_k ≤ 15/u.

Notation. c := n^{1/3} = u⁷. For real s > −1/2 put d := 2s + 1, f(s) := (k − s)/(2s + 1) = n/(2d) − 1/2 and f̃(s) := f(s) − 2s². ‖y‖ is the distance from y to the nearest integer. s_c := (c − 1)/2 (the s with d = c). Fixed choices: δ := 3/u (≤ 1/2), β := 3/4, Y := βu³, η := 4Y/c = 3/u⁴, e := (1 + η)³.

Step 1 (rounding cost). For an integer 0 ≤ s ≤ k with k − s = (2s+1)q_s + r_s, put φ = r_s/(2s+1) = f(s) − q_s ∈ [0, 1) and g(s) := s² + f(s). The s-term of E is s² + q_s + min(r_s, 2s + 2 − r_s) = min(g + 2sφ, g + (2s+2)(1 − φ)) ≤ g(s) + (2s+2)‖f(s)‖. By the identity of the lower bound (x = s + 1/2), g(s) − 3κ² + κ = (x−κ)²(x+2κ)/x − (x − κ) − 1/4 + 1/(4x), which is ≤ 3(x − κ)² when x ≥ κ (then (x+2κ)/x ≤ 3, −(x−κ) ≤ 0 and 1/(4x) ≤ 1/4). So for every integer s with κ ≤ s + 1/2 ≤ k + 1/2:

  E − 3κ² + κ ≤ 3(x − κ)² + (2x + 1)‖f(s)‖.   (F1)

Step 2 (derivatives). d/ds = 2 d/dd, so f̃'(s) = −n/d² − 4s, f̃''(s) = 4n/d³ − 4 = 4((c/d)³ − 1) and f̃''' = −24n/d⁴ < 0. For integer s, ‖f(s)‖ = ‖f̃(s)‖ since 2s² ∈ ℤ. Let y := s − s_c ∈ [Y, 2Y]; then d − c = 2y and c < d ≤ c + 4Y = c(1 + η). Writing −f̃''(s) = 4(d − c)(d² + dc + c²)/d³ and using 3c² ≤ d² + dc + c² ≤ 3d²:

  ω₋ := 24Y/(c e) ≤ −f̃''(s) ≤ 48Y/c =: ω₊   (Y ≤ y ≤ 2Y).   (F2)

(Upper: 12(d−c)/d ≤ 24y/c ≤ 48Y/c. Lower: 12(d−c)c²/d³ ≥ 24y/(c(1+η)³).) In particular f̃' is strictly decreasing on [s_c + Y, s_c + 2Y].

Step 3 (a rational slope). Put Λ₀ := (Y/2)ω₋ = 12Y²/(c e) and q := ⌈1/Λ₀⌉. By (F2), f̃' decreases by at least Λ₀ ≥ 1/q on [s_c + Y, s_c + 1.5Y]; an interval of length ≥ 1/q contains a point p/q (p ∈ ℤ), so by continuity there is s* ∈ [s_c + Y, s_c + 1.5Y] with f̃'(s*) = p/q.

Step 4 (a monotone march). Put T := 1 + ⌈(2/(q²ω₋))^{1/2}⌉, s₀ := ⌈s*⌉, s_t := s₀ + qt and A_t := f̃(s_t) − pt for 0 ≤ t ≤ T. Assume
- (M1) qT + 1 ≤ Y/2, so that every s_t and every point between s* and s_T lies in [s_c + Y, s_c + 2Y];
- (M2) q(qT + 1)ω₊ ≤ 2δ.
By the mean value theorem, A_{t+1} − A_t = q(f̃'(ξ_t) − f̃'(s*)) = −q ∫_{s*}^{ξ_t} (−f̃'') for some ξ_t ∈ (s_t, s_{t+1}). As qt ≤ s_t − s* ≤ ξ_t − s* ≤ s_{t+1} − s* ≤ qT + 1, (F2) gives −q(qT+1)ω₊ ≤ A_{t+1} − A_t ≤ −q²t ω₋. So (A_t) is decreasing with steps at most 2δ by (M2), and A₀ − A_T ≥ q²ω₋ T(T−1)/2 ≥ q²ω₋(T−1)²/2 ≥ 1. The interval [A_T, A₀] therefore contains an integer N, and N lies between two consecutive terms A_{t+1} ≤ N ≤ A_t, at distance ≤ 2δ from each other, so one of them is within δ of N. For that t, ‖f(s_t)‖ = ‖f̃(s_t)‖ = ‖A_t‖ ≤ δ (A_t − f̃(s_t) = −pt ∈ ℤ).

Step 5 (the conditions, u ≥ 6). q ≤ 1/Λ₀ + 1 = ue/(12β²) + 1 =: Q, and T ≤ 2 + (2/(q²ω₋))^{1/2} gives qT + 1 ≤ 2Q + 1 + (2/ω₋)^{1/2} =: L with (2/ω₋)^{1/2} = (ce/(12Y))^{1/2} = u²√e/3. For u ≥ 6: e ≤ e₀ := (1 + 3/6⁴)³ < 1.0069606, Q ≤ q₁u with q₁ := e₀/6.75 + 1/6 < 0.3158461, and L ≤ l₁u² with l₁ := 2q₁/6 + 1/36 + √e₀/3 < 0.4675512.
- (M1): L ≤ l₁u² ≤ (3/8)u³ = Y/2, since (3/8)u ≥ 2.25 > l₁.
- (M2): q(qT+1)ω₊ ≤ Q·L·48β/u⁴ = 36QL/u⁴ ≤ 36q₁l₁/u < 5.3163/u ≤ 6/u = 2δ.

Step 6 (conclusion). Take s := s_t from Step 4. Then y = s − s_c ≤ (s* − s_c) + 1 + qT ≤ 1.5Y + L ≤ y₁u³ with y₁ := 1.125 + l₁/6 < 1.2029252. Also x = s + 1/2 = c/2 + y ≥ κ, because 2κ = (2k)^{1/3} ≤ c; and τ := c/2 − κ ∈ [0, 1/6], because c − (2k)^{1/3} ≤ 1/(3(2k)^{2/3}) ≤ 1/3. Hence x − κ = y + τ ≤ y₁u³ + 1/6, 2x + 1 = c + 2y + 1 ≤ u⁷ + 2y₁u³ + 1, and s ≤ k. By (F1),

  E − 3κ² + κ ≤ 3(y₁u³ + 1/6)² + 3(u⁷ + 2y₁u³ + 1)/u,

and κ ≥ c/2 − 1/6 = u⁷/2 − 1/6. Dividing, u·θ_k ≤ [3(y₁ + 1/(6u³))² + 3(1 + 2y₁/u⁴ + 1/u⁷)] / (1/2 − 1/(6u⁷)) ≤ [3(1.2036969)² + 3(1.0018600)]/0.4999994 < 14.7045 for u ≥ 6. ∎

Remarks. (i) The point is that f̃'' = 4((c/d)³ − 1) vanishes at d = c: near the optimum, f has, modulo integers (after subtracting 2s²), a cubic Taylor approximation with small leading coefficient −4/c, so its values at the integers cannot all avoid a neighbourhood of ℤ over a window of length ≍ c^{3/7}. (ii) The exponent 1/21 is not optimised; the exact numerics below decay faster. (iii) Translation: P = k²/2 + E/2 with k²/2 = n²/8 − n/4 + 1/8, 3κ²/2 = (3/8)(n−1)^{2/3}, κ/2 = (n−1)^{1/3}/4, so P = n²/8 − n/4 + 1/8 + (3/8)(n−1)^{2/3} + ((θ_k − 1)/4)(n−1)^{1/3}; with θ_k ∈ [−1/(2κ), 15/u] and κ/u ≤ c/(2u) = n^{2/7}/2 this gives the Corollary.

Numerical sanity check (NOT a proof; code/theta_table.py, exact integer E with a proved window, fixed random seed): sample minimum and maximum of θ_k per decade of k.

| k in | samples | min θ_k (at k) | max θ_k (at k) |
|---|---:|---|---|
| [1e4, 1e5) | 200 | -0.0121392 (72689) | 0.934953 (20789) |
| [1e5, 1e6) | 200 | 0.00165259 (809464) | 0.722483 (218845) |
| [1e6, 1e7) | 200 | -0.00403912 (2150051) | 0.712498 (1597299) |
| [1e7, 1e8) | 200 | -0.00129504 (56868917) | 0.552105 (61738314) |
| [1e8, 1e9) | 200 | -0.00073891 (170290729) | 0.550344 (333777535) |
| [1e9, 1e10) | 200 | 0.00210399 (9756403724) | 0.41259 (2012217297) |
| [1e10, 1e11) | 200 | 0.00101502 (60890908891) | 0.21863 (62817041048) |
| [1e11, 1e12) | 200 | 0.00214859 (702988262796) | 0.174857 (594269345153) |
| [1e12, 1e13) | 200 | 0.000268154 (1251943925268) | 0.198842 (7418002256215) |
| [1e13, 1e14) | 200 | 0.000293045 (16247332205951) | 0.108373 (16898609914711) |
| [1e14, 1e15) | 200 | 0.0015803 (840193667038190) | 0.092046 (214543779335266) |
| [1e15, 1e16) | 200 | 0.0006081 (3673166059253725) | 0.0684822 (7504295160878119) |
| [1e16, 1e17) | 200 | 0.000170044 (93575353821532042) | 0.0583128 (14193745806657655) |
| [1e17, 1e18) | 200 | 0.000222456 (108536334521020827) | 0.0532528 (114244810673830297) |
| [1e18, 1e19) | 200 | 0.000916308 (7881146557941076711) | 0.0331184 (7410514327699275215) |
| [1e19, 1e20) | 200 | 9.87558e-5 (68024132250987348973) | 0.0276036 (58336899411717030469) |
| [1e20, 1e21) | 200 | 0.000344672 (973064800845282638933) | 0.0180068 (620102074850137954261) |
| [1e21, 1e22) | 200 | 0.000222177 (3608231050682547747773) | 0.0151826 (6339038964364073914306) |
| [1e22, 1e23) | 200 | 7.96371e-5 (71110850276192979799260) | 0.0112627 (75243207886443490253630) |
| [1e23, 1e24) | 200 | 0.000152969 (273631974393985562100410) | 0.00950662 (851864503038297941757811) |
| [1e24, 1e25) | 200 | 0.000151511 (7132956064280974467772994) | 0.00770835 (2382119518364636082864171) |
| [1e25, 1e26) | 200 | 1.95886e-5 (89640283953215141882485272) | 0.00493967 (39947645945202541411481706) |
| [1e26, 1e27) | 200 | 8.02577e-5 (150135083804448504594251398) | 0.00414784 (211797927233804024726027728) |
| [1e27, 1e28) | 200 | 3.61638e-6 (9208319952084787962258883702) | 0.00386362 (5747893381074716680139017524) |
| [1e28, 1e29) | 200 | 8.17888e-6 (10784528368506072576125909665) | 0.00308439 (88086437864667937302632190950) |
| [1e29, 1e30) | 200 | 5.05333e-6 (634909212381429633796502087169) | 0.00246585 (796733259046292314941630960110) |
| [1e30, 1e31) | 200 | 1.66265e-5 (7095731686492646429010939784331) | 0.00215274 (4144645985897239233858815745460) |

The sample maxima fall from 0.93 near k = 10⁴ to 0.0022 near k = 10³⁰, consistent with θ_k → 0. A sample maximum is not the maximum over the decade.

code/lemma_check.py replays Steps 3–6 for sampled k with n ≥ 6²¹ and checks key consequences of the construction (actual step sizes, a hit, the bound 15; exact rationals for f̃ at integers, 80-digit arithmetic for s*): 480 samples (20 per decade, 10¹⁷ ≤ k < 10⁴¹) all pass; the largest u·θ at the s produced is 13.62 (proved bound 14.7045). This checks the arithmetic of the construction, not the proof.

## 9. Verification (all AI checks; run from code/)

| check | command | result |
|---|---|---|
| upper construction, n ≤ 201 | `python verify_upper.py 3 201` | 100/100 OK (upper201.out) |
| numeric hypotheses, 101 ≤ k ≤ 33 000 | `python conds5.py 101 20000`, `python conds5.py 20001 33000` | fails 0 |
| summary exhaustion, k ≤ 100 | `g++ -O2 -o exhaust exhaust.cpp && ./exhaust 1 100` | left = 0 for all k (exhaust100.out, 13 s) |
| brute force n ≤ 25 (independent) | `./pn 25 25` etc., `./arc all`, `realize.py pnNN.out | ./arc one` | P = 1,3,6,9,14,20,26,34,43,52,63,75 = formula (pn21.out, pn23.out, pn25.out); n = 25 witness realized, arc-level P(T) = 75 |
| asymptotic range | `python asym2.py 10000 100000` | θ ∈ [−0.0221, 0.9910] |
| θ_k per decade, 10⁴ ≤ k < 10³¹ (not a proof) | `python theta_table.py 4 31 200` | table in Section 8 (theta_table.out) |
| replay of Theorem F's construction (not a proof) | `python lemma_check.py 17 41 20` | all 480 samples OK (lemma_check.out) |

What is argued in prose only: Lemmas A–E, Section 6 inequalities, the validity of the summary bound Z, and Theorem F. The programs check numeric hypotheses and finite cases; they do not check the prose.

## Appendix A. Proof of Lemma A (self-contained, D free)

Assume D ≥ 0, k ≥ 2D + 1 and (H) at h = 0: |S(X)| ≥ ν_0 = (k − D)/2 > 0 for |X| ∈ {k, k+1}. Put B = k − D = 2ν_0; note B ≥ D + 1 > D.

Dummy and blocks. Append a dummy entry 0 to the 2k+1 centered scores z(v) ∈ [−k, k]. A choice of k+1 of the 2k+2 positions is a real k-set (dummy chosen) or a real (k+1)-set, with the same sum; so every such sum is ≥ ν_0 or ≤ −ν_0, and the complementary choice (again k+1 positions) has the negated sum. Sort the augmented list (with multiplicities) and cut it at every adjacent difference ≥ B; the pieces are the blocks. Inside a block adjacent entries differ by < B, so interchanging a selected position with an adjacent unselected one changes the sum by less than 2ν_0 and cannot change its sign (a sum ≥ ν_0 stays > −ν_0, hence ≥ ν_0). Sliding the selected positions of each block to an initial segment shows: the sign of a choice depends only on how many positions it selects in each block. With no cut, every choice has the same counts as its complement, which has the opposite sign; so there is at least one cut.

At most one cut on each side of 0. The dummy 0 is an entry, so no gap straddles 0, and each gap lies in [−k, 0] or in [0, k]. Two cuts on one side would require 2B ≤ k, impossible since 2B = 2k − 2D ≥ k + 1 (as k ≥ 2D + 1). So there are one or two cuts, and with two cuts there is one on each side. Reversing all arcs negates every z and every S, preserves (H) and P(T), and mirrors the list. So we may assume either a single cut below 0, or two cuts with the low outer block at least as large as the high one.

Groups. Let L be the real entries below the lower cut, J those above the upper cut (J = ∅ with one cut), M the other real entries; a = |L|, b = |J|, m = |M| = n − a − b. The block just above the lower cut contains the dummy, so its least entry is ≤ 0, and every low entry is ≤ −B: d⁺(v) − k ≤ −(k − D), i.e. d⁺(v) ≤ D. Symmetrically, every high entry is ≥ B, i.e. d⁻(v) ≤ D. Arcs inside L give Σ_L d⁺ ≥ a(a−1)/2, so a(a−1)/2 ≤ aD and a ≤ 2D + 1; likewise b ≤ 2D + 1 (A1). Every middle entry exceeds every low entry by ≥ B, and low entries are ≥ −k, so z ≥ −k + B = −D; with two cuts also z ≤ k − B = D (A3). More precisely, for a low outdegree ℓ, a high indegree h' and a middle z, the two cuts give ℓ − D ≤ z ≤ D − h'.

Index. For a choice put index = (#selected in L) − (#selected in J). The complementary choice has index a − b − index.

One cut (b = 0). The index is the selected low count j. Every 0 ≤ j ≤ a occurs: a ≤ 2D + 1 ≤ k, so the k + 1 − j remaining selections fit among the 2k + 2 − a ≥ k + 2 non-low positions. Here there are two blocks, and the block counts are determined by j, so the sign depends only on j. If a were even, j = a/2 would be closed under complement, which has the opposite sign; so a = 2s + 1 and the counts s and s + 1 (complementary) have opposite signs. Take a choice with j = s and replace one selected non-low (one exists, as k + 1 − s ≥ 1) by an unselected low (one exists, as a − s ≥ 1). Every low entry is smaller than every non-low entry, so the sum strictly decreases and the count becomes s + 1. If count s were negative, count s + 1 would also be negative, a contradiction. So index s is positive and index s + 1 is negative.

Two cuts. Write a − b = 2s + ε with ε ∈ {0, 1} (a ≥ b). Index-s choices have block counts (s + q, k + 1 − s − 2q, q) in (L, M ∪ {dummy}, J). The feasible q are the integers with 0 ≤ q ≤ b and 0 ≤ k + 1 − s − 2q ≤ m + 1 (s + q ≤ a holds as s + b ≤ a), an integer interval. It is nonempty: at q = ⌊b/2⌋ the middle count is k + 1 − s − b + (b mod 2), which equals (m+1)/2 + (b mod 2) if ε = 0 and m/2 + 1 + (b mod 2) if ε = 1 (m = 2k + 1 − 2s − ε − 2b). Both lie in [1, m + 1], as m ≥ 2k + 1 − 2(2D + 1) ≥ 1, and m is even, so m ≥ 2, when ε = 1. If q and q + 1 are both feasible, the q-profile selects at least two augmented middle positions and leaves a spare low and a spare high. By the within-block sliding we may assume that the dummy and one real middle z are selected. Replacing them by an unselected low (outdegree ℓ) and an unselected high (indegree h') changes the sum by (ℓ − k) + (k − h') − z = ℓ − h' − z ∈ [ℓ − D, D − h'] ⊆ [−D, D]. As D < B = 2ν_0, the sign is kept, and the profile becomes q + 1. So all index-s choices have one sign. If ε = 0, complementation maps index s to index s with the opposite sign, a contradiction. So ε = 1, a = b + 2s + 1, and index s + 1 (the complement) has the opposite sign. At q = ⌊b/2⌋ there is a selected augmented middle position and a spare low (a − s − q ≥ s + 1). Exchanging them strictly decreases the sum and gives index s + 1; hence index s is positive.

Conclusion. In both cases a = b + 2s + 1, so 2s + b = a − b − 1 + b ≤ 2D and m = 2k + 1 − a − b = 2(k − s − b) (A2). Every real set X of size k or k + 1 is a choice (add the dummy if |X| = k) with the same sum and the same index, so S(X) ≥ ν_0 at index s and S(X) ≤ −ν_0 at index s + 1 (A4). ∎

## Appendix B. Balancing lemma (used in Section 7)

For an integer list x_1 ≤ … ≤ x_r (r ≥ 1) with sum A = rv + u, v = ⌊A/r⌋, 0 ≤ u < r (also for A < 0), and 0 ≤ t ≤ r, the sum of the t smallest entries is at most f(r, A, t) = tv + max(0, t − r + u); put f(0, 0, 0) = 0.
Proof. For t = 0 the sum is 0 = f. For t ≥ 1, if x_t ≤ v, the first t entries sum to at most tv. Otherwise x_t ≥ v + 1, so the last r − t entries sum to at least (r − t)(v + 1), and the first t to at most A − (r − t)(v + 1) = tv + (t − r + u). By integrality these cases are exhaustive, so the sum is ≤ max(tv, tv + t − r + u) = f(r, A, t). ∎
In Section 7, for a fixed profile the choices within L, J and M are independent, so the least S over the profile is the sum of the three group minima, and each group minimum is bounded by f applied to that group's list of z-values (for J through the d⁻-values, as z = k − d⁻ there: the q highs with the smallest z are those with the largest d⁻, and their d⁻-sum is H₀ minus the sum of the b − q smallest d⁻, hence ≥ H₀ − f(b, H₀, b − q)). This gives the bound Z.
