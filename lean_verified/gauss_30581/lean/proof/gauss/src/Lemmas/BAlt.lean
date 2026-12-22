import Lemmas.BDrop

/-! Assertion B: the descent alternative at each odd prime, and combination of two
primes giving the same alternative. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_lcm (W W₁ W₂ p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (h1 : W = p * W₁) (h2 : W = r * W₂) (X : ℤ)
    (hx1 : (W₁ : ℤ) ∣ X) (hx2 : (W₂ : ℤ) ∣ X) : (W : ℤ) ∣ X := by
  have hrW₁ : r ∣ W₁ := by
    have : r ∣ p * W₁ := h1 ▸ h2 ▸ dvd_mul_right r W₂
    rcases (Nat.Prime.dvd_mul hr).mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp h) (Ne.symm hpr)
    · exact h
  obtain ⟨K, rfl⟩ := hrW₁
  have hW₂ : W₂ = p * K := by
    have : r * W₂ = r * (p * K) := by rw [← h2, h1]; ring
    exact Nat.eq_of_mul_eq_mul_left hr.pos this
  subst hW₂
  obtain ⟨y₁, hy₁⟩ := hx1
  obtain ⟨y₂, hy₂⟩ := hx2
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp at hy₁; rw [hy₁]; exact dvd_zero _
  have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  have e : (r : ℤ) * y₁ = p * y₂ := by
    have : (K : ℤ) * (r * y₁) = K * (p * y₂) := by push_cast at hy₁ hy₂; linear_combination hy₂ - hy₁
    exact mul_left_cancel₀ hKz this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y₁ := by
    have : (p : ℤ) ∣ r * y₁ := ⟨y₂, e⟩
    rcases hpz.dvd_or_dvd this with h | h
    · have := Int.natCast_dvd_natCast.mp h
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp hr).mp this) hpr
    · exact h
  obtain ⟨z, rfl⟩ := hpy
  refine ⟨z, ?_⟩
  rw [hy₁, h1]; push_cast; ring

/-- The alternative (1) at an odd prime `p ∣ W`, with `W = p * W₁`. -/
theorem b_alt (W p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpW : p ∣ W)
    (u b d : ℤ) (hB : BHyp W u b) (hd : Odd d)
    (hdW : (W : ℤ) ∣ u*d + b - ((W/2 : ℕ) : ℤ))
    (IH : ∀ W', W' ∣ W → W' < W → BNec W') (a : ℤ) (L : ℕ)
    (hz : twistedSum 1 u b W a L = 0) :
    W = p * (W/p) ∧ (((W/p : ℕ) : ℤ) ∣ (L : ℤ) ∨ ((W/p : ℕ) : ℤ) ∣ dcentre a L - d) := by
  obtain ⟨T, hT, hWT⟩ := b_hyp_even hB
  obtain ⟨e, m, hpm, hWm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : W ≠ 0) p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hWm
    exact hpm (hWm ▸ hpW)
  obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
  have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
  have hWp : W / p = p^i * m := by
    rw [hWm, pow_succ, show p^i * p * m = p * (p^i * m) by ring,
      Nat.mul_div_cancel_left _ hp.pos]
  refine ⟨by rw [hWp, hWm]; ring, ?_⟩
  rw [hWp]
  exact b_drop W p i m hp hp2 hWm hc u b d hB hd hdW IH a L hz

end GaussVanishing
