# REVISIONS: PROOF.md v1.0 → v1.3 (partition max-cut P(n), odd n)

AI checks only. The author (an AI system), 20 Dec 2026. v1.1, v1.2 and v1.3 were produced after an internal read and independent reviews (AI systems). Part A lists every change from v1.0 (R1–R7 in v1.1, R8–R10 in v1.2, R11 in v1.3); parts B and C are side notes.

## A. Changes

R1. Section 6, logical order (the one substantive defect). v1.0 skipped s when l* < s, and bounded b by b*, before checking Lemma B at level s (k > D + D_s, (k−s)(k−D_s) > (s+1)k) and k ≥ 4D − 2s. But l* < s and b ≤ b* are consequences of Lemma D, which needs exactly those hypotheses for the actual b, known at that point only to satisfy 2s + b ≤ 2D (A2). This affected 16 188 skipped (k, s) pairs in 101 ≤ k ≤ 33 000.
Fix: Section 6 now runs (N1); (N0) k ≥ 4D; (N2); (N3) for every s ≤ s*: k > D + D_s, (k−s)(k−D_s) > (s+1)k, k − 2s² − 2s > 0; and only then l*, the skip, b* and (N5)/(N6). (N0) gives k ≥ s + 2b ((B2) for b > 0 at every level) and k ≥ 2s + 2b (Lemmas D and E) for the actual b. The old (N4) is covered by (N0) and (N3). The analytic range k ≥ 32 000 gets (N0) and (N3) lines (4D ≤ 12.8κ² < 4κ³; 9.82κ² < 4κ³).
New checker code/conds5.py (exact rationals, conditions named N0..N6, repaired order): fails 0 on 101 ≤ k ≤ 33 000. It also counts 16 188 pairs skipped after (N3) passed, 530 (k, s) pairs needing the per-b loop (all with k ≤ 20 000), and 0 uses of the (N2) fallback s* = D. Independent reviewer checks of the repaired order also gave 0 failures (one of them on 86 ≤ k ≤ 34 000). v1.0's conds4.py is not part of this packet.

R2. Lemma D: the hypothesis reads "k ≥ 2s + 2b for the actual b (given by (N0))".

R3. Lemmas C and E: the sets used are nonempty, now stated in the text. Lemma C: c = k − s − h ≥ 1 (k ≥ 4D + h and s ≤ D give c ≥ 3D; if D = 0 then s = 0 and c = k − h ≥ 1), c' = k − s + h ≥ c and c' ≤ m by k ≥ s + 2b + h. Lemma E: p = k − 2s ≥ 1 (for s ≥ 1, k > D + D_s ≥ 2s) and k ≤ m by k ≥ 2s + 2b.

R4. Section 6, (V): rounding. 2(3.2/3)^{3/2}·1.094 = 2.4104, so "≤ 2.41κ³" becomes "≤ 2.42κ³"; then LHS − RHS ≥ (6 − 1.78 − 2.42)κ³ = 1.8κ³ > 0, unchanged.

R5. Section 8: along k = 4m³ + 6m² + 3m, κ³ = (m + 1/2)³ − 1/8, so 3κ² − κ = 3m² + 2m + 1/4 + O(1/m) and E ≤ 3m² + 2m = 3κ² − κ − 1/4 + O(1/m) (v1.0 omitted −1/4). liminf c_n = −1/4 is unchanged. (The v1.1 sentence that limsup c_n = 0 is only numerical is superseded by R8, which proves c_n → −1/4.)

R6. Self-containedness: Appendix A gives a full proof of Lemma A with D free (v1.0 cited the bisection note in cuts_all_18070), and Appendix B proves the balancing lemma used in Section 7 and explains how it gives Z.

R7. Wording: Section 7's "levels up to h = 2" now says that maxh = 2 is the largest level at which some tuple is first excluded; Section 6 says conds5 fails for 56 values of 2 ≤ k ≤ 100 (mostly at (N0)), the range of the exhaustion.

R8 (v1.2). Corollary corrected and strengthened. v1.0 and v1.1 claimed, from numerics on 10⁴ ≤ k < 10⁵ only, that the n^{1/3} coefficient does not converge. That claim is false and is deleted everywhere (PROOF.md, STATEMENT.md, README.md). New Theorem F (Section 8, elementary, self-contained): θ_k := (E − 3κ² + κ)/κ ≤ 15·n^{−1/21} for n ≥ 6²¹; with θ_k ≥ −1/(2κ) this gives θ_k → 0. Hence P(n) = n²/8 − n/4 + (3/8)n^{2/3} − (1/4)n^{1/3} + O(n^{2/7}), with the explicit two-sided bound −1/4 ≤ P(n) − [n²/8 − n/4 + 1/8 + (3/8)(n−1)^{2/3} − (1/4)(n−1)^{1/3}] ≤ (15/4)n^{2/7} for n ≥ 6²¹. The idea of the proof is that f(s) = (k−s)/(2s+1) minus 2s² has second derivative 4((c/d)³ − 1), which vanishes at d = 2s + 1 = n^{1/3}. A rational-slope point (Step 3) and a monotone march along an arithmetic progression of s (Step 4) then force ‖f(s)‖ ≤ 3n^{−1/21} for some s with s − (n^{1/3} − 1)/2 ≍ n^{1/7}. The old "limsup c_n ≈ 0 numerically" sentence is replaced by the proved limit.

R9 (v1.2). Numerical sanity checks, labelled as not proofs. code/theta_table.py gives exact θ_k for 200 random k per decade, 10⁴ ≤ k < 10³¹, using a proved s-window; the sample maxima fall from 0.93 to 0.0022 (table in Section 8). code/lemma_check.py replays the construction of Theorem F with all its inequalities on 480 sampled k with 10¹⁷ ≤ k < 10⁴¹.

R10 (v1.2). Wording. Section 3 sketch and Appendix A now say that two breaks on one side would require 2B ≤ k, which is impossible since 2B = 2k − 2D ≥ k + 1. Section 6 gains a remark (observed in independent review, checked here) that (N3) already follows from (N0), k − 2s² − 2s > 0 and k ≥ 101.

R11 (v1.3, wording only; no code or output changed). STATEMENT.md: "the minimum E(k)" instead of "the s-term"; the limit is stated as convergence of the normalized coefficient; the planning note names the proof for the bisection problem in the public folder cuts_all_18070. Lemma C: direct justification of c ≥ 1 from (B1) and s ≤ D. Theorem F: Remark (i) speaks of a cubic Taylor approximation after subtracting 2s²; the Step 5/6 constants carry more digits (e₀ < 1.0069606, q₁ < 0.3158461, l₁ < 0.4675512, 36q₁l₁ < 5.3163, y₁ < 1.2029252, final bound 14.7045); the lemma_check description says it checks key consequences of the construction. README states the Python requirement plainly.

## B. Even n

For even n the source already settles the question exactly; it is not open.
- Theorem `general_lower_bound` (main.tex line 597; called Theorem 1 in STATEMENT.md): P(T) ≥ B(T) ≥ n²/8 − n/4 for every tournament of even order.
- Proposition `prop:construction_even` (line 805): a regular tournament on n − 1 vertices plus one vertex dominating it has P(T) ≤ n²/8 − n/4.
- So P(n) = B(n) = n²/8 − n/4 exactly for all even n (Table 1, line 654). The lower-bound proof is Lemma `general_bound_even` (line 1098).
- The source has no open statement for even n. Its open sentence (line 674) concerns P(n), which is open only for odd n. The method here is not needed for even n.

## C. Lean plan

The Lean project of the bisection result (public folder cuts_all_18070; 17 lemma modules, about 3.3k lines) is the starting point. First lock a new Challenge statement: `2·P(2k+1) = k² + E(k)` for all k ≥ 1, with E written via sInf as C is there. The definitions are the same as there except `partitionNumber T = (univ.powerset).sup (cutValue T)`.

C.1. Reuse as is or with renaming:
- `Defs` and `Reduction`: arcsFrom_eq, inside_arcs, sum_outDeg, out_low/out_high. These give 2C_T(X) = |X|(n−|X|) − 2|S(X)| for every size, not only for ⌊n/2⌋.
- `Core`: Cex, prep_exists, Blocks. This is Lemma A's block structure with hypotheses 0 ≤ D and 2D < k. We need Cex instantiated with ν_0 from (H) at sizes k and k+1.
- `Layers`: same_profile, layer_step, layer_const, central_layers. This is (A4).
- `Swap`, `OrderStat` (exists_min_subset, exists_max_subset, avg_le, avg_ge), and `MinSub`/`Check`: the balancing bound `least`, which is f.
- `Landau` and `Upper`: landau_plus/minus and cut_plus/minus. These give the construction and its score computation. The cut inequalities gain the h-terms (s−h)² − (s−h) ≥ 0, a one-line nlinarith change.
- `Assembly`: the exact_of_bounds pattern.

C.2. New modules:
1. `Arith` for E. Define E, prove its parity, the q_s/r_s form, and the minimizer normalisation e ≤ s, t ≥ 1.
2. `LayersH`, for Lemma B. Prove that adding or removing one good middle preserves the sign, by induction on g. Then do the bad-middle count for b = 0.
3. `Means`, for Lemmas C and D. Each is one cross-multiplied inequality from avg_le/avg_ge, then linear arithmetic.
4. `Integrality`, for Lemma E. The two cases are short. They use order statistics of a sorted list, and OrderStat already provides min/max subsets.
5. `Final`: combine the j-version of (i) and (ii) with E ≤ cost.
6. `Large`: Section 6 without real numbers. Choose an integer r with 4r³ ≤ k < 4(r+1)³ (r ≥ 20). Bound D by the cost at s = r+1, as a polynomial in r. Then every (N*) condition is a polynomial inequality in r, s, b, l with box constraints, for nlinarith or polyrith-style certificates.
   - The term s·l* ≤ 2(D/3)^{3/2} needs care. Replace it by the integer bound s(D − s²) ≤ 2r³ + O(r²), using D ≤ 3r² + O(r) and max_s s(3r² − s²) = 2r³.
7. `Mid`: the range 101 ≤ k < K_analytic, by `decide +kernel` on a Nat/Int rewrite of conds5.
   - Kernel cost forces the analytic threshold down. With 32 000 the per-b loop up to k = 387 plus the corner path above would be roughly 10⁶ rational evaluations, likely too slow for the kernel.
   - Plan: tighten Section 6 (keep l ≥ s + b/2, use D ≤ 3r² + 3r + 1 instead of 3.2r²) to aim at r ≥ 8 (k ≥ 2048). Then kernel-check 101..2047, with clearing denominators by integer cross-multiplication.
8. `Small`: the exhaustion for 2 ≤ k ≤ 100.
   - The bisection project kernel-checked about 107k summaries (7 orders). This one has about 10⁸ in total (14.6M at k = 100 alone), which is too many for `decide +kernel`.
   - Options: (i) prune tuples by Lemma C's s-bound and Lemma D's l-bound before enumerating; (ii) lower the analytic+mid threshold so the exhaustion is only needed for k ≤ 50 (about 10⁶ summaries); (iii) a certificate format with one (h, x, q) witness per tuple, checked rather than searched, as the bisection project's `order-N.txt` files do.

Estimated split:
- Reused: about 60% of the bisection project's lines (Defs, Reduction, Core, Layers, Swap, OrderStat, MinSub, Check, Landau, Upper, Assembly).
- New: Arith-E, LayersH, Means, Integrality, Final, Large, plus the two finite modules.

The main risks are the kernel cost of the finite ranges (modules 7 and 8) and the polynomial certificate for the s·l* term.
