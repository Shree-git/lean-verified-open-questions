import Lemmas.Bridge

open Finset Polynomial
namespace GaussVanishing

theorem sum_poly {ι : Type} (s : Finset ι) (t : ι → ℕ) :
    ∃ f : Polynomial ℤ, ∀ z : ℂ, aeval z f = ∑ i ∈ s, z ^ t i := by
  refine ⟨∑ i ∈ s, (X : Polynomial ℤ) ^ t i, ?_⟩
  intro z
  simp

theorem integer_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) (N : ℕ)
    (hn : 0 < N) (hf : ∀ i ∈ s, f i ^ N = 1) :
    ∃ g : Polynomial ℤ, ∀ c : ℕ, aeval (root N ^ c) g = ∑ i ∈ s, f i ^ c := by
  obtain ⟨t, -, ht⟩ := sum_powers s f N hn hf
  obtain ⟨g, hg⟩ := sum_poly s t
  refine ⟨g, fun c => ?_⟩
  rw [hg]
  apply sum_congr rfl
  intro i hi
  rw [ht i hi, ← pow_mul, ← pow_mul, Nat.mul_comm]

end GaussVanishing
