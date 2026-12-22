import Lemmas.Orthogonal

namespace GaussVanishing
open Finset

theorem freq_zero (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w m i : ℕ)
    (hw : 0 < w) (hm : 0 < m) (hc : Nat.Coprime w m) (hi : Nat.Coprime i w)
    (hV : ∀ k ∈ s, V k ^ m = 1)
    (hz : ∑ k ∈ s, V k * root w ^ f k = 0) :
    freq s f V w i = 0 := by
  obtain ⟨c, hwc, hmc⟩ := Nat.chineseRemainder hc i 1
  have hcw : Nat.Coprime c w := hwc.gcd_eq.trans hi
  have hcm : Nat.Coprime c m := hmc.gcd_eq.trans (by simp)
  have hf (k : ℤ) (hk : k ∈ s) :
      (V k * root w ^ f k) ^ (w*m) = 1 := by
    rw [mul_pow, pow_mul, pow_mul, root_period w hw, one_pow, mul_one,
      ← pow_mul, Nat.mul_comm, pow_mul, hV k hk, one_pow]
  have h := power_zero s (fun k => V k * root w ^ f k) (w*m) c
    (Nat.mul_pos hw hm) (hcw.mul_right hcm) hf hz
  unfold freq
  rw [← h]
  apply sum_congr rfl
  intro k hk
  rw [mul_pow, pow_eq_pow_of_modEq hmc (hV k hk), pow_one,
    pow_eq_pow_of_modEq hwc (root_period w hw (f k))]

theorem lift_eq (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (p j m : ℕ)
    (hp : p.Prime) (hm : 0 < m) (hc : Nat.Coprime p m)
    (hV : ∀ k ∈ s, V k ^ m = 1)
    (hz : ∑ k ∈ s, V k * root (p^(j+1)) ^ f k = 0)
    (x y : ℤ) (hxy : (p : ℤ)^j ∣ x-y) :
    fibre s f V (p^(j+1)) x = fibre s f V (p^(j+1)) y := by
  have hw : 0 < p^(j+1) := pow_pos hp.pos _
  apply mul_left_cancel₀ (show ((p^(j+1) : ℕ) : ℂ) ≠ 0 by exact_mod_cast hw.ne')
  rw [← invert_freq s f V _ hw, ← invert_freq s f V _ hw]
  apply sum_congr rfl
  intro i _
  by_cases hi : p ∣ i
  · congr 1
    rw [root_eq _ hw]
    obtain ⟨a, ha⟩ := hxy
    obtain ⟨b, rfl⟩ := hi
    refine ⟨-(b : ℤ)*a, ?_⟩
    push_cast
    rw [pow_succ]
    linear_combination -(p : ℤ)*b*ha
  · have hi' := (hp.coprime_iff_not_dvd.mpr hi).symm.pow_right (j+1)
    rw [freq_zero s f V _ m i hw hm (hc.pow_left _) hi' hV hz, zero_mul, zero_mul]

end GaussVanishing
