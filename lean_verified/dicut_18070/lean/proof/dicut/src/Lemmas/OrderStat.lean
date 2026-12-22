import Mathlib
import Lemmas.Swap

/-!
# Extremal subsets and averaging (generic finite-set facts)

* `exists_min_subset`: an `r`-subset of `B` of least `f`-sum; every element inside is at most
  every element outside (exchange property).
* `exists_max_subset`: the same with largest sum.
* `avg_le`: if every element of `A ⊆ B` is at most every element of `B \ A`, then
  `|B \ A| · Σ_A f ≤ |A| · Σ_{B \ A} f`.
-/

namespace TournamentPartition

variable {α : Type*} [DecidableEq α]

theorem exists_min_subset (B : Finset α) (f : α → ℤ) (r : ℕ) (hr : r ≤ B.card) :
    ∃ A ⊆ B, A.card = r ∧ (∀ A' ⊆ B, A'.card = r → ∑ v ∈ A, f v ≤ ∑ v ∈ A', f v) ∧
      (∀ x ∈ A, ∀ y ∈ B, y ∉ A → f x ≤ f y) := by
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (B.powersetCard r) (fun A => ∑ v ∈ A, f v)
    (Finset.powersetCard_nonempty.mpr hr)
  rw [Finset.mem_powersetCard] at hA
  refine ⟨A, hA.1, hA.2, fun A' hA' hc => hmin A' (Finset.mem_powersetCard.mpr ⟨hA', hc⟩), ?_⟩
  intro x hx y hy hyA
  by_contra hlt
  push Not at hlt
  have hyA' : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
  have hmem : insert y (A.erase x) ∈ B.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hy
      · exact hA.1 (Finset.mem_of_mem_erase hw)
    · rw [Finset.card_insert_of_notMem hyA', Finset.card_erase_of_mem hx, hA.2]
      have : 1 ≤ r := by rw [← hA.2]; exact Finset.card_pos.mpr ⟨x, hx⟩
      omega
  have h1 := hmin _ hmem
  rw [Finset.sum_insert hyA', Finset.sum_erase_eq_sub hx] at h1
  linarith

theorem exists_max_subset (B : Finset α) (f : α → ℤ) (r : ℕ) (hr : r ≤ B.card) :
    ∃ A ⊆ B, A.card = r ∧ (∀ A' ⊆ B, A'.card = r → ∑ v ∈ A', f v ≤ ∑ v ∈ A, f v) ∧
      (∀ x ∈ A, ∀ y ∈ B, y ∉ A → f y ≤ f x) := by
  obtain ⟨A, hAB, hc, hmin, hex⟩ := exists_min_subset B (fun v => -f v) r hr
  refine ⟨A, hAB, hc, fun A' hA' hc' => ?_, fun x hx y hy hyA => ?_⟩
  · have := hmin A' hA' hc'
    simp only [Finset.sum_neg_distrib] at this
    linarith
  · have := hex x hx y hy hyA
    linarith

theorem avg_le (A B : Finset α) (f : α → ℤ) (hAB : A ⊆ B)
    (hx : ∀ x ∈ A, ∀ y ∈ B, y ∉ A → f x ≤ f y) :
    ((B \ A).card : ℤ) * ∑ v ∈ A, f v ≤ (A.card : ℤ) * ∑ v ∈ B \ A, f v := by
  have h0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ B \ A, (f y - f x) := by
    apply Finset.sum_nonneg
    intro x hxA
    apply Finset.sum_nonneg
    intro y hy
    rw [Finset.mem_sdiff] at hy
    linarith [hx x hxA y hy.1 hy.2]
  have h1 : ∑ x ∈ A, ∑ y ∈ B \ A, (f y - f x)
      = (A.card : ℤ) * ∑ v ∈ B \ A, f v - ((B \ A).card : ℤ) * ∑ v ∈ A, f v := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
  linarith

theorem avg_ge (A B : Finset α) (f : α → ℤ) (hAB : A ⊆ B)
    (hx : ∀ x ∈ A, ∀ y ∈ B, y ∉ A → f y ≤ f x) :
    (A.card : ℤ) * ∑ v ∈ B \ A, f v ≤ ((B \ A).card : ℤ) * ∑ v ∈ A, f v := by
  have := avg_le A B (fun v => -f v) hAB (fun x hx' y hy hyA => by linarith [hx x hx' y hy hyA])
  simp only [Finset.sum_neg_distrib, mul_neg] at this
  linarith

end TournamentPartition
