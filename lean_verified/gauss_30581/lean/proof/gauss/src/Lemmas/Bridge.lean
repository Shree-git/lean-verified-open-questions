import Lemmas.Defs

open Finset
noncomputable section
namespace GaussVanishing

def root (N : ℕ) : ℂ := e (1 / (N : ℝ))
def quad (u b k : ℤ) : ℤ := u*k^2 + b*k

theorem root_primitive (N : ℕ) (h : 0 < N) : IsPrimitiveRoot (root N) N := by
  simpa [root, e, div_eq_mul_inv] using Complex.isPrimitiveRoot_exp N h.ne'

theorem e_div (N : ℕ) (m : ℤ) : e ((m : ℝ) / N) = root N ^ m := by
  unfold root e
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem root_eq (N : ℕ) (h : 0 < N) (i j : ℤ) :
    root N ^ i = root N ^ j ↔ (N : ℤ) ∣ i-j := by
  have nz : root N ≠ 0 := ((root_primitive N h).isUnit h.ne').ne_zero
  rw [← (root_primitive N h).zpow_eq_one_iff_dvd, zpow_sub₀ nz, div_eq_one_iff_eq]
  exact zpow_ne_zero _ nz

theorem twisted_eq (θ : ℂ) (u b : ℤ) (W : ℕ) (a : ℤ) (L : ℕ) :
    twistedSum θ u b W a L =
      ∑ k ∈ interval a L, θ ^ k * root W ^ quad u b k := by
  unfold twistedSum
  apply sum_congr rfl
  intro k _
  rw [← e_div]
  simp [quad]

theorem sum_powers {ι : Type} (s : Finset ι) (f : ι → ℂ) (N : ℕ)
    (hN : 0 < N) (hf : ∀ i ∈ s, f i ^ N = 1) :
    ∃ t : ι → ℕ, (∀ i ∈ s, t i < N) ∧ ∀ i ∈ s, f i = root N ^ t i := by
  classical
  letI : NeZero N := ⟨hN.ne'⟩
  have ex (i : ι) : ∃ j : ℕ, j < N ∧ (i ∈ s → f i = root N ^ j) := by
    by_cases hi : i ∈ s
    · obtain ⟨j,hj,h⟩ := (root_primitive N hN).eq_pow_of_pow_eq_one (hf i hi)
      exact ⟨j,hj,fun _ => h.symm⟩
    · exact ⟨0,hN,fun h => (hi h).elim⟩
  choose t ht ht' using ex
  exact ⟨t, fun i _ => ht i, ht'⟩

end GaussVanishing
