import Lemmas.Intervals

/-! The part of an interval sum on one residue class, as a sum over an interval
of indices. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem progression (f : ℤ → ℂ) (a x : ℤ) (L h : ℕ) (hh : 0 < h) :
    ∃ b : ℤ, ∃ l : ℕ, a ≤ x+h*b ∧ x+h*b < a+h ∧
      a+L ≤ x+h*(b+l) ∧ x+h*(b+l) < a+L+h ∧
      (∑ k ∈ interval a L with (h : ℤ) ∣ k-x, f k) =
      ∑ j ∈ interval b l, f (x+h*j) := by
  have hpos : (0 : ℤ) < h := by exact_mod_cast hh
  have hne : (h : ℤ) ≠ 0 := ne_of_gt hpos
  have hlt : ∀ m n : ℤ, (h : ℤ) * m < h * n → m < n := fun m n hmn =>
    lt_of_mul_lt_mul_left hmn (le_of_lt hpos)
  have hle : ∀ m n : ℤ, m ≤ n → (h : ℤ) * m ≤ h * n := fun m n hmn =>
    mul_le_mul_of_nonneg_left hmn (le_of_lt hpos)
  set b : ℤ := -((x - a) / h) with hb
  set c : ℤ := -((x - a - L) / h) with hc
  have hb1 : x + h * b = a + (x - a) % h := by
    have := Int.emod_add_mul_ediv (x - a) h
    rw [hb]; linarith
  have hc1 : x + h * c = a + L + (x - a - L) % h := by
    have := Int.emod_add_mul_ediv (x - a - L) h
    rw [hc]; linarith
  have r1 := Int.emod_nonneg (x - a) hne
  have r2 := Int.emod_lt_of_pos (x - a) hpos
  have r3 := Int.emod_nonneg (x - a - L) hne
  have r4 := Int.emod_lt_of_pos (x - a - L) hpos
  have hbc : b ≤ c := by
    have : b - 1 < c := hlt _ _ (by nlinarith)
    omega
  refine ⟨b, (c - b).toNat, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have : b + ((c - b).toNat : ℤ) = c := by omega
    rw [this]; linarith
  · have : b + ((c - b).toNat : ℤ) = c := by omega
    rw [this]; linarith
  have hbl : b + ((c - b).toNat : ℤ) = c := by omega
  refine Finset.sum_nbij' (fun k => (k - x) / h) (fun j => x + h * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, mem_interval] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hkx : x + h * ((k - x) / h) = k := by
      rw [Int.mul_ediv_cancel' hk3]; ring
    rw [mem_interval, hbl]
    constructor
    · have : b - 1 < (k - x) / h := hlt _ _ (by nlinarith)
      omega
    · exact hlt _ _ (by nlinarith)
  · intro j hj
    rw [mem_interval, hbl] at hj
    rw [Finset.mem_filter, mem_interval]
    refine ⟨⟨?_, ?_⟩, ⟨j, by ring⟩⟩
    · have := hle _ _ hj.1; linarith
    · have := hle _ _ (show j ≤ c - 1 by omega); nlinarith
  · intro k hk
    rw [Finset.mem_filter] at hk
    show x + h * ((k - x) / h) = k
    rw [Int.mul_ediv_cancel' hk.2]; ring
  · intro j _
    show (x + h * j - x) / h = j
    rw [show x + h * j - x = h * j by ring, Int.mul_ediv_cancel_left _ hne]
  · intro k hk
    rw [Finset.mem_filter] at hk
    show f k = f (x + h * ((k - x) / h))
    rw [Int.mul_ediv_cancel' hk.2]; ring_nf

end GaussVanishing
