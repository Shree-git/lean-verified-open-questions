import Lemmas.Fourth.Defs

/-!
# Lower bound for `E`: `3κ² − κ − 1/3 < E(k)` for `k ≥ 1`

For naturals `s, t` with `d = 2s + 1`, `s² + t + |k − s − d t| ≥ s² + (k − s)/d`, and
`d (s² + (k − s)/d − 3κ² + κ + 1/3) = 6κ (w − 1/6)² + 2w³ − 2w² + w/6 + 1/2` with
`w = s + 1/2 − κ` and `κ³ = k/4`; the right side is positive.
-/

namespace TournamentPartition

namespace FourthLower

/-- `κ ≥ 0` and `κ³ = k/4`. -/
theorem kappa_facts (k : ℕ) : 0 ≤ kappa k ∧ kappa k ^ 3 = (k : ℝ) / 4 := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
  refine ⟨Real.rpow_nonneg h0 _, ?_⟩
  unfold kappa
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The polynomial inequality behind the bound, for real `s ≥ 0`, `κ ≥ 0`. -/
theorem poly_pos (s κ : ℝ) (hs : 0 ≤ s) (hκ : 0 ≤ κ) :
    0 < (2 * s + 1) * s ^ 2 + 4 * κ ^ 3 - s - (2 * s + 1) * (3 * κ ^ 2 - κ - 1 / 3) := by
  set w := s + 1 / 2 - κ with hw
  have key : (2 * s + 1) * s ^ 2 + 4 * κ ^ 3 - s - (2 * s + 1) * (3 * κ ^ 2 - κ - 1 / 3)
      = 6 * κ * (w - 1 / 6) ^ 2 + (2 * w ^ 3 - 2 * w ^ 2 + w / 6 + 1 / 2) := by
    rw [hw]; ring
  have key2 : (2 * s + 1) * s ^ 2 + 4 * κ ^ 3 - s - (2 * s + 1) * (3 * κ ^ 2 - κ - 1 / 3)
      = 6 * (s + 1 / 2) * (w - 1 / 6) ^ 2 + 1 / 2 - 4 * w ^ 3 := by
    rw [hw]; ring
  rcases le_or_gt 0 w with h | h
  · rw [key]
    have h1 : 0 ≤ 6 * κ * (w - 1 / 6) ^ 2 := by positivity
    nlinarith [mul_nonneg h (sq_nonneg (w - 1 / 2)), sq_nonneg (w - 1 / 2)]
  · rw [key2]
    have h1 : 0 ≤ 6 * (s + 1 / 2) * (w - 1 / 6) ^ 2 := by positivity
    have h2 : w ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h
    linarith

/-- `s² + t + |k − s − (2s+1) t| ≥ s² + (k − s)/(2s+1)` for reals `s, t ≥ 0`. -/
theorem term_ge (k s t : ℝ) (hs : 0 ≤ s) (_ht : 0 ≤ t) :
    s ^ 2 + (k - s) / (2 * s + 1) ≤ s ^ 2 + t + |k - s - (2 * s + 1) * t| := by
  have hd : 0 < 2 * s + 1 := by linarith
  have h : (k - s) / (2 * s + 1) ≤ t + |k - s - (2 * s + 1) * t| := by
    rw [div_le_iff₀ hd]
    rcases le_or_gt 0 (k - s - (2 * s + 1) * t) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  linarith

/-- The bound for one pair `(s, t)`. -/
theorem pair_bound (k s t : ℕ) :
    3 * kappa k ^ 2 - kappa k - 1 / 3
      < (s : ℝ) ^ 2 + t + |(k : ℝ) - 2 * s * t - s - t| := by
  obtain ⟨hκ, h3⟩ := kappa_facts k
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hd : (0 : ℝ) < 2 * s + 1 := by linarith
  have e1 : (k : ℝ) - 2 * s * t - s - t = (k : ℝ) - s - (2 * s + 1) * t := by ring
  rw [e1]
  refine lt_of_lt_of_le ?_ (term_ge k s t hs ht)
  have hp := poly_pos s (kappa k) hs hκ
  have hk4 : (k : ℝ) = 4 * kappa k ^ 3 := by rw [h3]; ring
  rw [hk4]
  have hq : s ^ 2 + (4 * kappa k ^ 3 - s) / (2 * s + 1) - (3 * kappa k ^ 2 - kappa k - 1 / 3)
      = ((2 * s + 1) * s ^ 2 + 4 * kappa k ^ 3 - s
          - (2 * s + 1) * (3 * kappa k ^ 2 - kappa k - 1 / 3)) / (2 * s + 1) := by
    field_simp
    ring
  have := div_pos hp hd
  linarith

end FourthLower

open FourthLower in
/-- `3κ² − κ − 1/3 < E(k)` for every `k ≥ 1`. -/
theorem E_gt_core (k : ℕ) (hk : 1 ≤ k) :
    3 * kappa k ^ 2 - kappa k - 1 / 3 < (E k : ℝ) := by
  clear hk
  have hne : ({e : ℕ | ∃ s t : ℕ, e = s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t)}).Nonempty :=
    ⟨_, 0, 0, rfl⟩
  obtain ⟨s, t, hst⟩ := Nat.sInf_mem hne
  have hE : (E k : ℝ) = (s : ℝ) ^ 2 + t + |(k : ℝ) - 2 * s * t - s - t| := by
    unfold E
    rw [hst]
    push_cast
    rw [Nat.cast_natAbs]
    push_cast
    ring
  rw [hE]
  exact pair_bound k s t


end TournamentPartition
