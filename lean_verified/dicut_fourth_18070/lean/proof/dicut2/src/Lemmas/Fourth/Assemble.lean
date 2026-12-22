import Lemmas.Exact
import Lemmas.Fourth.Lower
import Lemmas.Fourth.Upper

namespace TournamentPartition

private theorem fourth_identity (k : ℕ) (hk : 1 ≤ k) :
    2 * ((minPartition (2*k+1) : ℝ) - fourTerms k) =
      (E k : ℝ) - (3 * kappa k ^ 2 - kappa k) := by
  have hp : 2 * (minPartition (2*k+1) : ℝ) = (k:ℝ)^2 + E k := by
    exact_mod_cast P_exact k hk
  have hn : 0 < ((2*k : ℕ):ℝ) := by positivity
  have hw : 0 ≤ kappa k := by unfold kappa; positivity
  have h1 : ((2*k:ℕ):ℝ)^((1:ℝ)/3) = 2*kappa k := by
    have h3 : (((2*k:ℕ):ℝ)^((1:ℝ)/3))^3 = (2*kappa k)^3 := by
      rw [FourthUpper.cubic _ hn.le,mul_pow, kappa, FourthUpper.cubic _ (by positivity)]
      push_cast
      ring
    exact le_antisymm
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp h3.le)
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp h3.ge)
  have h2 : ((2*k:ℕ):ℝ)^((2:ℝ)/3) = 4*kappa k^2 := by
    rw [show (2:ℝ)/3 = 1/3+1/3 by norm_num, Real.rpow_add hn, h1]
    ring
  unfold fourTerms
  rw [h2,h1]
  push_cast
  linarith

theorem P_fourth_order_lower_core (k : ℕ) (hk : 1 ≤ k) :
    fourTerms k - 1 / 6 < (minPartition (2 * k + 1) : ℝ) := by
  linarith only [fourth_identity k hk, E_gt_core k hk]

theorem P_fourth_order_upper_core (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (minPartition (2 * k + 1) : ℝ)
      ≤ fourTerms k + 134 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have h : 1 ≤ k := by omega
  linarith only [fourth_identity k h, E_le_core k hk]

end TournamentPartition
