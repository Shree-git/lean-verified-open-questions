# STATEMENT: the partition max-cut P(n) of tournaments, odd n

AI checks only. The author (an AI system), 20 Dec 2026 (times are from date -u). Source: Kawarabayashi, Picasarri-Arrieta and Zu, "Maximum cuts of tournaments", arXiv 2612.18070v1. Line numbers refer to the v1 main.tex.

## Definition (source lines 572-580, 646)

- T is a tournament on vertex set V with |V| = n.
- For X ⊆ V, C_T(X) = min(e_T(X, V∖X), e_T(V∖X, X)), the smaller of the two directed crossing arc counts.
- P(T) = max over all X ⊆ V of C_T(X). The part sizes are unrestricted, so this is not a bisection.
- P(n) = min of P(T) over all tournaments T of order n.
- B(T) and B(n) are the same with |X| = ⌊n/2⌋ (the bisection version). Hence P(T) ≥ B(T) and P(n) ≥ B(n).

## What the source proves (odd n = 2k+1)

- Theorem 1 (line 597): P(T) ≥ B(T) ≥ n²/8 − n/4 − 1/8.
- Theorem 4 (line 632, proof in Section 7, lines 1839-2135): P(T) ≥ n²/8 − n/4 + (3/8)n^{2/3} − O(n^{1/3}). The constant is not explicit. The key Lemma 21 needs n ≥ n_0, also not explicit.
- Theorem 5 (line 640, proof at lines 1054-1081): there is T with P(T) ≤ n²/8 − n/4 + (3/8)n^{2/3} + O(n^{1/3}).
  - It uses the tournament 𝒯(s,t,ℓ) of Lemma 15 (line 835).
  - Its order is n = 4st + 2s + 2t + 2ℓ + 1.
  - The bound comes from Lemma 16(ii) (line 949): P(𝒯(s,t,ℓ)) ≤ n²/8 − n/4 + (s² + t + ℓ)/2 + 1/8.
- So P(n) = n²/8 − n/4 + (3/8)n^{2/3} + O(n^{1/3}), as in Table 1 (line 656).
- Open sentence (line 674): "It would also be interesting to tighten the fourth-order term for P(n)."

## Elementary identity used everywhere (double counting; it holds for every T)

Let d⁺ be the out-degree and z(v) = d⁺(v) − k. For |X| = x and S(X) = Σ_{v∈X} z(v):

- e(X,Y) − e(Y,X) = 2S(X) and e(X,Y) + e(Y,X) = x(n − x).
- Hence 2C_T(X) = x(n − x) − 2|S(X)|, and P(T) depends only on the score list.
- With x = k − h (complements give the sizes k + 1 + h):
  P(T) = k(k+1)/2 − min_{h ≥ 0} [ h(h+1)/2 + μ_h(T) ], where μ_h(T) = min over |X| = k − h of |S(X)|.

## Exact target

Conjecture (P-formula): for every odd n = 2k + 1 ≥ 1,

  P(n) = (k² + E(n))/2,  where E(n) = min over integers s, t ≥ 0 of s² + t + |k − 2st − s − t|.

Equivalently P(n) = n²/8 − n/4 + 1/8 + E(n)/2. E(n) ≡ k (mod 2), so the value is an integer.

Simplest form of E: put k − s = (2s+1)q_s + r_s with 0 ≤ r_s ≤ 2s. Then

  E(n) = min over 0 ≤ s ≤ k of [ s² + q_s + min(r_s, 2s + 2 − r_s) ].

The minimum E(k) is (2k)^{2/3}·(3/4) + O(k^{1/3}). (Planning note as of 01:30Z. Since proved in PROOF.md, Theorem F (v1.2 onward): E = 3κ² − κ + o(κ) with κ = (k/4)^{1/3}, so the fourth-order term is −(1/4)n^{1/3} + O(n^{2/7}) and the normalized coefficient converges to −1/4.)

Compare the bisection formula (public folder cuts_all_18070): B(n) = (k² + C(n) − 1)/2 with C(n) − 1 = min s + t + |k − 2st − s − t|. The only change is s ↦ s².

## Status of the two directions

Upper bound P(n) ≤ (k² + E(n))/2: proved, modulo writing it up.

- Case ℓ = k − 2st − s − t ≥ 0: this is the source's Lemma 16(ii).
- Case ℓ = −e < 0: take the variant used for the bisection formula (cuts_all_18070), where e vertices of Y_R are sent to the other half and have out-degree k + s − 1.
  - Same computation: μ_h ≥ st − sh − e for all h ≥ 0, hence min_h [h(h+1)/2 + μ_h] ≥ st − e − s(s−1)/2.
  - This gives P ≤ (k² + s² + t + e)/2.
  - The configuration needs 2e ≤ (2s+1)t. A minimizer can be taken with e ≤ s or ℓ ≥ 0: if e > s, replace (t, −e) by (t − 1, 2s + 1 − e), which is no worse. With t ≥ 1 this gives 2e ≤ 2s ≤ (2s+1)t; minimizers with t = 0 are dominated.
- Check: an explicit score list for (s,t,e) = (2,4,1), n = 43, evaluated by exact subset sums, gives P = 225 = (441 + 9)/2.

Lower bound P(n) ≥ (k² + E(n))/2: superseded — proved in PROOF.md (v1.0 20 Dec, 02:05Z; v1.1, v1.2 and v1.3 with the changes listed in REVISIONS.md). The planning notes below are kept as written at 01:30Z. The planned route extends the proof for the bisection problem in the public folder cuts_all_18070.

- h = 0 layer: the gap/sign lemma with D = E − 2 still gives the low/middle/high block structure and index s. This needs only k > 2D.
- Layers h > 0: the persistence of the index-s sign across sizes k − h, together with the order-statistic bounds, gives ν_h ≤ st − sh. That closes the case ℓ ≥ 0 at h = s.
- Case ℓ < 0: a sharper control of the top middle order statistics is needed. A naive bound gives only max(s² + t − e, s + t + e). Whether the conjecture's s² + t + e is right there is the first thing to settle.
- The two candidate formulas differ first at n = 43: E = 9 (P = 225) against max-form 7 (P = 224). Settling P(43) separates them.

## Exact small values (independent brute force, not from any reduction)

Two independent computations; neither uses C(n), E(n) or the gap/sign machinery.

1. Arc level (code/arc.cpp, mode `all`): every labelled tournament of order n ≤ 7, every X ⊆ V, counting arcs directly.
   - n = 3: 8 tournaments, min P = 1.
   - n = 5: 1,024 tournaments, min P = 3.
   - n = 7: 2,097,152 tournaments, min P = 6.
2. Score level (code/pn.cpp):
   - It enumerates all Landau score lists (sorted; prefix sums ≥ C(r,2); total nk). The visited and pruned counts must sum to the independently memoized total.
   - For each list it computes P exactly as max over all sizes j and all reachable j-subset sums A of j(n − j) − 2|A − jk|, halved, by bitset subset-sum DP over all sizes.
   - Pruning only discards prefixes whose value already reaches the incumbent. There is no seed.
   - Each minimizing list was realized as a tournament by path reversal (code/realize.py), and P(T) was recomputed at arc level over all 2^n subsets (arc.cpp, mode `one`). All agree.

| n | score lists | P(n) | arc-level check of witness | (k²+E)/2 | B(n) |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 1 | 1 (exhaustive) | 1 | 1 |
| 5 | 9 | 3 | 3 (exhaustive) | 3 | 3 |
| 7 | 59 | 6 | 6 (exhaustive) | 6 | 6 |
| 9 | 490 | 9 | 9 | 9 | 9 |
| 11 | 4,639 | 14 | 14 | 14 | 14 |
| 13 | 48,107 | 20 | 20 | 20 | 20 |
| 15 | 531,469 | 26 | 26 | 26 | 26 |
| 17 | 6,157,068 | 34 | 34 | 34 | 34 |
| 19 | 73,996,100 | 43 | 43 | 43 | 43 |
| 21 | 915,695,102 | 52 | 52 | 52 | 52 |
| 23 | 11,605,141,649 | 63 | 63 | 63 | 63 |
| 25 | 150,021,775,417 | 75 | 75 | 75 | 74 |

For n ≤ 23, P(n) = B(n). This is expected, since s ≤ 1 there and s² = s. The first order where the partition and bisection answers differ is n = 25 (formula 75 against B = 74). The first order where the s² term really matters is n = 43. So small brute force confirms the formula only in its degenerate range. The proof must carry the real content.

Witness score lists (sorted out-degrees):

- n = 21: 2⁵ 9⁸ 16⁸.
- n = 23: 1 2³ 10¹² 18⁷.

- n = 25: 0 2³ 11¹⁴ 20⁷ (realized by path reversal; arc-level P(T) = 75 over all 2²⁵ subsets).
