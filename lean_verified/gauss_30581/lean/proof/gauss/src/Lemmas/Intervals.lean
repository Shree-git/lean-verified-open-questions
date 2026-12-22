import Lemmas.Defs

/-! Sums over integer intervals: reindexing, splitting and reflection. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem mem_interval {a k : ℤ} {L : ℕ} : k ∈ interval a L ↔ a ≤ k ∧ k < a + L := by
  unfold interval
  exact Finset.mem_Ico

theorem interval_range (f : ℤ → ℂ) (a : ℤ) (L : ℕ) :
    ∑ k ∈ interval a L, f k = ∑ j ∈ range L, f (a + j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => a + (j : ℤ)) (fun k : ℤ => (k - a).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [mem_interval]
    omega
  · intro k hk
    rw [mem_interval] at hk
    rw [Finset.mem_range]
    omega
  · intro j _
    simp
  · intro k hk
    rw [mem_interval] at hk
    show a + ((k - a).toNat : ℤ) = k
    omega
  · intro j _
    rfl

theorem interval_add (f : ℤ → ℂ) (a : ℤ) (L M : ℕ) :
    ∑ k ∈ interval a (L + M), f k =
      (∑ k ∈ interval a L, f k) + ∑ k ∈ interval (a + L) M, f k := by
  rw [interval_range, interval_range, interval_range, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem interval_reflect (f : ℤ → ℂ) (a : ℤ) (L : ℕ) :
    ∑ k ∈ interval a L, f (dcentre a L - k) = ∑ k ∈ interval a L, f k := by
  refine Finset.sum_nbij' (fun k => dcentre a L - k) (fun k => dcentre a L - k)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_interval] at hk ⊢
    unfold dcentre
    omega
  · intro k hk
    rw [mem_interval] at hk ⊢
    unfold dcentre
    omega
  · intro k _
    ring
  · intro k _
    ring
  · intro k _
    rfl

theorem interval_card (a : ℤ) (L : ℕ) : (interval a L).card = L := by
  unfold interval
  rw [Int.card_Ico]
  omega

theorem interval_shift (f : ℤ → ℂ) (a t : ℤ) (L : ℕ) :
    ∑ k ∈ interval (a + t) L, f k = ∑ k ∈ interval a L, f (k + t) := by
  rw [interval_range, interval_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem interval_zero (f : ℤ → ℂ) (a : ℤ) : ∑ k ∈ interval a 0, f k = 0 := by
  rw [interval_range]
  simp

end GaussVanishing
