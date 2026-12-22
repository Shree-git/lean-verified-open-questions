import Lemmas.Fourth.Assemble

namespace TournamentPartition

theorem E_gt (k : ℕ) (hk : 1 ≤ k) :
    3 * kappa k ^ 2 - kappa k - 1 / 3 < (E k : ℝ) := by
  exact E_gt_core k hk

theorem E_le (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (E k : ℝ) ≤ 3 * kappa k ^ 2 - kappa k + 268 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  exact E_le_core k hk

theorem P_fourth_order_lower (k : ℕ) (hk : 1 ≤ k) :
    fourTerms k - 1 / 6 < (minPartition (2 * k + 1) : ℝ) := by
  exact P_fourth_order_lower_core k hk

theorem P_fourth_order_upper (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (minPartition (2 * k + 1) : ℝ)
      ≤ fourTerms k + 134 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  exact P_fourth_order_upper_core k hk

end TournamentPartition
