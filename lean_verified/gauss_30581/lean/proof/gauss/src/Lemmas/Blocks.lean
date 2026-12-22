import Lemmas.Intervals

/-! A sum that is twisted by a nontrivial root of unity over each period
vanishes on full blocks. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem block_zero (f : ℤ → ℂ) (T P : ℕ) (z : ℂ) (hz : z^P = 1) (hne : z ≠ 1)
    (hs : ∀ k : ℤ, f (k+T) = z*f k) (a : ℤ) (L : ℕ) (hd : P*T ∣ L) :
    ∑ k ∈ interval a L, f k = 0 := by
  have hG : ∀ n : ℕ, ∀ b : ℤ,
      ∑ k ∈ interval (b + (n : ℤ) * T) T, f k = z ^ n * ∑ k ∈ interval b T, f k := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      rw [show b + ((n + 1 : ℕ) : ℤ) * T = (b + (n : ℤ) * T) + T by push_cast; ring,
        interval_shift]
      simp_rw [hs]
      rw [← Finset.mul_sum, ih, pow_succ]
      ring
  have hS : ∀ n : ℕ, ∑ k ∈ interval a (n * T), f k =
      (∑ i ∈ range n, z ^ i) * ∑ k ∈ interval a T, f k := by
    intro n
    induction n with
    | zero => simp [interval_zero]
    | succ n ih =>
      rw [show (n + 1) * T = n * T + T by ring, interval_add, ih,
        show a + ((n * T : ℕ) : ℤ) = a + (n : ℤ) * T by push_cast; ring, hG,
        Finset.sum_range_succ]
      ring
  obtain ⟨m, hm⟩ := hd
  rw [hm, show P * T * m = (P * m) * T by ring, hS, geom_sum_eq hne, pow_mul, hz,
    one_pow]
  simp

end GaussVanishing
