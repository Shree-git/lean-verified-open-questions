import Lemmas.Core
import Lemmas.MinSub
import Lemmas.Conclude

/-!
# Exclusion of block summaries

From the block structure of a counterexample one obtains, for each admissible index, a set of
size `k` or `k + 1` whose score sum is bounded by the balanced value of the block summaries.
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_shift_add (z : ι → ℤ) (c : ℤ) (A : Finset ι) :
    ∑ v ∈ A, (c + z v) = A.card * c + ∑ v ∈ A, z v := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

theorem sum_shift_sub (z : ι → ℤ) (c : ℤ) (A : Finset ι) :
    ∑ v ∈ A, (c - z v) = A.card * c - ∑ v ∈ A, z v := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]

/-- The bound for one index `(q, i)`. -/
theorem blocks_bound {k : ℕ} {D : ℤ} {z : ι → ℤ} (hc : Cex k D z) (L J : Finset ι) (s : ℕ)
    (hdisj : Disjoint L J) (hcard : L.card = J.card + 2 * s + 1)
    (hX : ∀ X : Finset ι, (X.card = k ∨ X.card = k + 1) → (X ∩ L).card = (X ∩ J).card + s →
      (k : ℤ) - D ≤ 2 * ∑ v ∈ X, z v)
    (q i t : ℕ) (hq : q ≤ J.card) (hi : i ≤ 1) (ht : s + 2 * q + t = k + i)
    (htm : t + L.card + J.card ≤ 2 * k + 1) :
    (k : ℤ) - D ≤ 2 * (-(s : ℤ) * k
      + least L.card (∑ v ∈ L, ((k : ℤ) + z v)) ((s : ℤ) + q)
      + least J.card (∑ v ∈ J, ((k : ℤ) - z v)) ((J.card : ℤ) - q)
      - ∑ v ∈ J, ((k : ℤ) - z v)
      + least ((2 * k + 1 : ℤ) - L.card - J.card)
          (((L.card : ℤ) - J.card) * k - ∑ v ∈ L, ((k : ℤ) + z v) + ∑ v ∈ J, ((k : ℤ) - z v))
          t) := by
  obtain ⟨TL, hTL, hTLc⟩ := exists_minSub (fun v => (k : ℤ) + z v) L (s + q) (by omega)
  obtain ⟨TJ, hTJ, hTJc⟩ := exists_minSub (fun v => (k : ℤ) - z v) J (J.card - q)
    (Nat.sub_le _ _)
  have hMc : ((L ∪ J)ᶜ).card = 2 * k + 1 - L.card - J.card := by
    rw [card_compl, card_union_of_disjoint hdisj, hc.card]
    omega
  obtain ⟨TM, hTM, hTMc⟩ := exists_minSub z (L ∪ J)ᶜ t (by omega)
  have d1 : Disjoint TL (J \ TJ) := disjoint_of_subset_left hTL.1
    (disjoint_of_subset_right sdiff_subset hdisj)
  have d2 : Disjoint (TL ∪ J \ TJ) TM := by
    refine disjoint_of_subset_left ?_ (disjoint_of_subset_right hTM.1 disjoint_compl_right)
    exact union_subset_union hTL.1 sdiff_subset
  have hJT : (J \ TJ).card = q := by
    rw [card_sdiff_of_subset hTJ.1, hTJc]
    omega
  have hXc : (TL ∪ J \ TJ ∪ TM).card = k + i := by
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hTLc, hJT, hTMc]
    omega
  have dTM_L : Disjoint TM L := disjoint_of_subset_left hTM.1
    (disjoint_of_subset_right subset_union_left disjoint_compl_left)
  have dTM_J : Disjoint TM J := disjoint_of_subset_left hTM.1
    (disjoint_of_subset_right subset_union_right disjoint_compl_left)
  have cL : cnt L (TL ∪ J \ TJ ∪ TM) = ((s + q : ℕ) : ℤ) := by
    rw [cnt_union _ _ _ d2, cnt_union _ _ _ d1, cnt_of_subset _ _ hTL.1,
      cnt_of_disjoint L (J \ TJ) (disjoint_of_subset_left sdiff_subset hdisj.symm),
      cnt_of_disjoint L TM dTM_L, hTLc]
    ring
  have cJ : cnt J (TL ∪ J \ TJ ∪ TM) = (q : ℤ) := by
    rw [cnt_union _ _ _ d2, cnt_union _ _ _ d1,
      cnt_of_disjoint J TL (disjoint_of_subset_left hTL.1 hdisj),
      cnt_of_subset J (J \ TJ) sdiff_subset, cnt_of_disjoint J TM dTM_J, hJT]
    ring
  rw [cnt_eq_card] at cL cJ
  have hidx : ((TL ∪ J \ TJ ∪ TM) ∩ L).card = ((TL ∪ J \ TJ ∪ TM) ∩ J).card + s := by
    have : (((TL ∪ J \ TJ ∪ TM) ∩ L).card : ℤ) = (((TL ∪ J \ TJ ∪ TM) ∩ J).card : ℤ) + s := by
      rw [cL, cJ]; push_cast; ring
    exact_mod_cast this
  have key := hX (TL ∪ J \ TJ ∪ TM) (by omega) hidx
  rw [sum_union d2, sum_union d1] at key
  -- the three parts
  have b1 := minSub_bound hTL
  have b2 := minSub_bound hTJ
  have b3 := minSub_bound hTM
  rw [hTLc] at b1
  rw [hTJc] at b2
  rw [hTMc, hMc] at b3
  have e1 := sum_shift_add z k TL
  rw [hTLc] at e1
  have e2 := sum_shift_sub z k (J \ TJ)
  rw [hJT] at e2
  have e3 := sum_sdiff (f := fun v => (k : ℤ) - z v) hTJ.1
  have eL := sum_shift_add z k L
  have eJ := sum_shift_sub z k J
  have eM : ∑ v ∈ (L ∪ J)ᶜ, z v
      = ((L.card : ℤ) - J.card) * k - ∑ v ∈ L, ((k : ℤ) + z v) + ∑ v ∈ J, ((k : ℤ) - z v) := by
    have h1 := sum_add_sum_compl (L ∪ J) z
    rw [hc.sum, sum_union hdisj] at h1
    linarith
  rw [eM] at b3
  have c1 : (((s + q : ℕ) : ℕ) : ℤ) = (s : ℤ) + q := by push_cast; ring
  have c2 : ((J.card - q : ℕ) : ℤ) = (J.card : ℤ) - q := by push_cast [hq]; ring
  have c3 : ((2 * k + 1 - L.card - J.card : ℕ) : ℤ) = (2 * k + 1 : ℤ) - L.card - J.card := by
    have : L.card + J.card ≤ 2 * k + 1 := by omega
    omega
  rw [c1] at b1 e1
  rw [c2] at b2
  rw [c3] at b3
  linarith

end TournamentPartition
