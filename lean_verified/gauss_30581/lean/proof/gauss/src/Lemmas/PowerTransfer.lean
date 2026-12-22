import Lemmas.IntegerPoly

open Finset Polynomial
namespace GaussVanishing

theorem primitive_transfer {x y : ℂ} {N : ℕ} (hn : 0 < N)
    (hx : IsPrimitiveRoot x N) (hy : IsPrimitiveRoot y N)
    (g : Polynomial ℚ) (hz : aeval x g = 0) : aeval y g = 0 := by
  have hd : minpoly ℚ x ∣ g := minpoly.dvd ℚ x hz
  rw [← cyclotomic_eq_minpoly_rat hx hn, cyclotomic_eq_minpoly_rat hy hn] at hd
  obtain ⟨q, rfl⟩ := hd
  rw [map_mul, minpoly.aeval, zero_mul]

theorem power_zero {ι : Type} (s : Finset ι) (f : ι → ℂ) (N c : ℕ)
    (hN : 0 < N) (hc : Nat.Coprime c N) (hf : ∀ i ∈ s, f i ^ N = 1)
    (hz : ∑ i ∈ s, f i = 0) : ∑ i ∈ s, f i ^ c = 0 := by
  obtain ⟨t, -, ht⟩ := sum_powers s f N hN hf
  let g : Polynomial ℚ := ∑ i ∈ s, X ^ t i
  have hg (z : ℂ) : aeval z g = ∑ i ∈ s, z ^ t i := by simp [g]
  have h : aeval (root N) g = 0 := by
    rw [hg, ← hz]
    exact sum_congr rfl fun i hi => (ht i hi).symm
  have hr := root_primitive N hN
  have hh := primitive_transfer hN hr (hr.pow_of_coprime c hc) g h
  rw [hg] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i hi
  rw [ht i hi, ← pow_mul, ← pow_mul, Nat.mul_comm]

end GaussVanishing
