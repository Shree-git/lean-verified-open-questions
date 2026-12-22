# Threshold note: the analytic range of Section 6 starts at k = 6912 (AI checks only)

Status: draft for referee review. The Lean proof does not use this note until it has passed review.

## Claim

The numeric hypotheses (N1), (N0), (N2), (N3), (U), (V) of PROOF.md Section 6 hold for every k ≥ 6912 = 4·12³.
The proof is the Section 6 argument word for word. The only change is that the numeric constants are computed at κ₀ = 12 instead of κ₀ = 20.
No new lemma is used.

Together with the exact check of the hypotheses for 101 ≤ k ≤ 7000 (or 86 ≤ k ≤ 7000; see the last section), this replaces the pair "analytic for k ≥ 32 000, computed for 101 ≤ k ≤ 33 000".

## Constants

Write κ = (k/4)^{1/3}, so κ ≥ κ₀ = 12. Every constant below is an upper bound that holds for all κ ≥ κ₀, because each one is decreasing in κ:

- α = 3 + 3/κ₀ + 1/κ₀² = 3.25695 (κ₀ = 20 gives 3.1525 ≤ 3.2, the constant used in PROOF.md).
- β = √α + 1/κ₀ ≤ 1.88804.
- σ = √α + 1/(2κ₀) ≤ 1.84637 (PROOF.md uses 1.82).
- ρ = σ² + σ/κ₀ ≤ 3.56294 (PROOF.md uses 3.42).
- r = 4κ₀/(4κ₀ − 2ρ) ≤ 1.17434 (PROOF.md uses 1.094).
- g = 2(α/3)^{3/2}·r ≤ 2.65679 (PROOF.md uses 2.42).

Square roots are rounded up to rationals with denominator 10⁹, and every check is made with exact rationals (threshold_check.py).

## Steps

Each step below is the same as the matching step in Section 6.

1. D bound. Take s = ⌈κ⌉ in the definition of E. Then E < (κ+1)² + κ + 2 + k/(2κ) = 3κ² + 3κ + 3, so D < 3κ² + 3κ + 1 ≤ ακ². D > 0 as in Section 8.
2. (N1), (N0). We have 4D ≤ 4ακ² ≤ 4κ³ = k because κ ≥ κ₀ > α. Since D ≥ 1 and κ > α, k ≥ 4D also gives k ≥ 2D + 1.
3. (N2) with h₁ = ⌈√D⌉ ≤ √α·κ + 1 ≤ βκ. Here D_h = D + h² + h, so D_{h₁} ≤ (α + β² + β/κ₀)κ². After dividing by κ², the three conditions become:
   - k > 2D + h₁² + h₁: 4κ > 2α + β² + β/κ₀ (margin 37.8 at κ₀);
   - k ≥ 4D + h₁: 4κ ≥ 4α + β/κ₀ (margin 34.8);
   - (k−D)(k−D_{h₁}) > (D+1)k, after dividing by κ⁴: (4κ − α)(4κ − α − β² − β/κ₀) > 4(α + 1/κ₀²)κ (margin 1679; the left side grows quadratically in κ and the right side linearly).
   As in Section 6, (D + h₁²)/(2h₁) ≤ √D + 1/2, so s* ≤ σκ.
4. For s ≤ s*: s² + s ≤ ρκ², D_s ≤ (α+ρ)κ², and k − 2s² − 2s ≥ (4κ − 2ρ)κ² > 0. Then k/(k − 2s² − 2s) ≤ r.
5. (N3). We need k > D + D_s, which holds because 4κ > 2α + ρ (margin 37.9). The second clause follows from (N0), k − 2s² − 2s > 0 and k ≥ 101, by the Remark after (N3) in Section 6.
6. (U). We have (k − 2s − 2b)/k ≥ 1 − 4D/k ≥ 1 − α/κ and ν_s = (k − D_s)/2 ≥ (4κ − α − ρ)κ²/2. Then (1 − α/κ)(4κ − α − ρ)/2 > α (margin 11.7), which is more than D − s² − s over κ².
7. (V). W ≤ s + 1 needs 2s(s+1) ≤ k/2, that is ρ ≤ κ (margin 8.4). As in Section 6, LHS − RHS ≥ (3/2)(k − D_s) − 8D − s·l*, and s·l* ≤ 2(D/3)^{3/2}·r ≤ gκ³. Dividing by κ² gives LHS − RHS ≥ (6 − g)κ − (3/2)(α + ρ) − 8α. This is linear in κ with slope 6 − g = 3.343 > 0, and its value at κ₀ = 12 is 3.833 > 0.

So the hypotheses hold for every k ≥ 6912. At κ₀ = 11 (k ≥ 5324), step 7 fails (value −0.71), so 6912 is the lowest threshold this argument gives without new ideas.

## Cross-checks

- At κ₀ = 20, the script gives α = 3.1525, σ = 1.8005, ρ = 3.332, r = 1.0909 and g = 2.350. Each is at most the matching constant printed in PROOF.md Section 6 (3.2, 1.82, 3.42, 1.094 and 2.4104).
- The exact checker (conds5.py) already passes every k in 101..33 000. So the new analytic range overlaps the computed range by a wide margin, and nothing new is claimed for any k at which a computation was run.
- threshold_check.out holds the output for κ₀ = 12 and κ₀ = 11.

## Use in Lean

The Lean proof would compute the hypotheses for 86 ≤ k ≤ 7000 with decide +kernel and prove k ≥ 6912 analytically as above. In Lean the analytic part avoids cube roots: it uses an integer t with 4t³ ≤ k < 4(t+1)³ and t ≥ 12 in place of κ. Those integer details are a separate formalization step; this note covers only the threshold value.

Kernel cost from Phase 0 (lean4 v4.35.0 kernel, one process, measured):

| computed range | fast checker CPU time (estimate from measured chunks) |
|---|---:|
| 86..33 000 | about 1.9 h |
| 86..7 000 | about 15 min |
