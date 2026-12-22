import Mathlib
import Lemmas.Defs

/-!
# Signs of balanced choices

An abstract finite set `E` with integer weights `w`.  A *choice* is a subset of size `N`.
All choices have a weight sum of absolute value at least `B / 2`, and complementation
negates the sum.  Exchanging two elements of nearly equal weight does not change the sign.
-/

namespace TournamentPartition

open Finset

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- `A` with `x` replaced by `y`. -/
def swp (A : Finset E) (x y : E) : Finset E := insert y (A.erase x)

theorem card_swp (A : Finset E) (x y : E) (hx : x ∈ A) (hy : y ∉ A) :
    (swp A x y).card = A.card := by
  unfold swp
  rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hx]
  have := card_pos.mpr ⟨x, hx⟩
  omega

theorem sum_swp (g : E → ℤ) (A : Finset E) (x y : E) (hx : x ∈ A) (hy : y ∉ A) :
    ∑ e ∈ swp A x y, g e = ∑ e ∈ A, g e - g x + g y := by
  unfold swp
  rw [sum_insert (fun h => hy (mem_of_mem_erase h)), ← add_sum_erase A g hx]
  ring

/-- Number of elements of `A` in `P`. -/
def cnt (P A : Finset E) : ℤ := ∑ e ∈ A, if e ∈ P then 1 else 0

theorem cnt_swp (P A : Finset E) (x y : E) (hx : x ∈ A) (hy : y ∉ A) :
    cnt P (swp A x y) = cnt P A - (if x ∈ P then 1 else 0) + (if y ∈ P then 1 else 0) :=
  sum_swp _ A x y hx hy

theorem cnt_eq_card (P A : Finset E) : cnt P A = ((A ∩ P).card : ℤ) := by
  unfold cnt
  rw [← filter_mem_eq_inter, card_filter]
  push_cast
  rfl

theorem cnt_nonneg (P A : Finset E) : 0 ≤ cnt P A := by
  rw [cnt_eq_card]; positivity

theorem cnt_le (P A : Finset E) : cnt P A ≤ P.card := by
  rw [cnt_eq_card]
  exact_mod_cast card_le_card inter_subset_right

theorem cnt_univ (P : Finset E) : cnt P univ = P.card := by
  rw [cnt_eq_card, univ_inter]

theorem cnt_compl (P A : Finset E) : cnt P Aᶜ = P.card - cnt P A := by
  have h := sum_add_sum_compl A (fun e => if e ∈ P then (1 : ℤ) else 0)
  have h2 := cnt_univ P
  unfold cnt at *
  linarith

theorem cnt_mid (L J A : Finset E) (hLJ : Disjoint L J) :
    cnt L A + cnt J A + cnt (L ∪ J)ᶜ A = A.card := by
  unfold cnt
  rw [← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  push_cast
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e ∈ L
  · have h2 : e ∉ J := disjoint_left.mp hLJ h1
    simp [h1, h2]
  · by_cases h2 : e ∈ J <;> simp [h1, h2]

theorem exists_mem_of_cnt_pos (P A : Finset E) (h : 0 < cnt P A) : ∃ e ∈ A, e ∈ P := by
  by_contra hcon
  push Not at hcon
  have : cnt P A = 0 := by
    unfold cnt
    exact sum_eq_zero fun e he => by simp [hcon e he]
  omega

theorem exists_spare (P A : Finset E) (h : cnt P A < P.card) : ∃ e ∈ P, e ∉ A := by
  by_contra hcon
  push Not at hcon
  have : A ∩ P = P := inter_eq_right.mpr hcon
  rw [cnt_eq_card, this] at h
  omega

theorem cnt_union (P A A' : Finset E) (h : Disjoint A A') :
    cnt P (A ∪ A') = cnt P A + cnt P A' := sum_union h

theorem cnt_of_subset (P A : Finset E) (h : A ⊆ P) : cnt P A = A.card := by
  rw [cnt_eq_card, inter_eq_left.mpr h]

theorem cnt_of_disjoint (P A : Finset E) (h : Disjoint A P) : cnt P A = 0 := by
  rw [cnt_eq_card, disjoint_iff_inter_eq_empty.mp h]
  simp

theorem exists_choice (L J : Finset E) (hLJ : Disjoint L J) (i q t : ℕ) (hi : i ≤ L.card)
    (hq : q ≤ J.card) (ht : t ≤ ((L ∪ J)ᶜ).card) :
    ∃ A : Finset E, A.card = i + q + t ∧ cnt L A = i ∧ cnt J A = q ∧ cnt (L ∪ J)ᶜ A = t := by
  obtain ⟨SL, hSL, hSLc⟩ := exists_subset_card_eq hi
  obtain ⟨SJ, hSJ, hSJc⟩ := exists_subset_card_eq hq
  obtain ⟨SM, hSM, hSMc⟩ := exists_subset_card_eq ht
  have dLM : Disjoint L (L ∪ J)ᶜ :=
    disjoint_left.mpr fun e he h => (mem_compl.mp h) (mem_union_left _ he)
  have dJM : Disjoint J (L ∪ J)ᶜ :=
    disjoint_left.mpr fun e he h => (mem_compl.mp h) (mem_union_right _ he)
  have d1 : Disjoint SL SJ := disjoint_of_subset_left hSL (disjoint_of_subset_right hSJ hLJ)
  have d2 : Disjoint (SL ∪ SJ) SM := by
    rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_left hSL (disjoint_of_subset_right hSM dLM),
      disjoint_of_subset_left hSJ (disjoint_of_subset_right hSM dJM)⟩
  refine ⟨SL ∪ SJ ∪ SM, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hSLc, hSJc, hSMc]
  · rw [cnt_union _ _ _ d2, cnt_union _ _ _ d1, cnt_of_subset L SL hSL,
      cnt_of_disjoint L SJ (disjoint_of_subset_left hSJ hLJ.symm),
      cnt_of_disjoint L SM (disjoint_of_subset_left hSM dLM.symm), hSLc]
    ring
  · rw [cnt_union _ _ _ d2, cnt_union _ _ _ d1, cnt_of_subset J SJ hSJ,
      cnt_of_disjoint J SL (disjoint_of_subset_left hSL hLJ),
      cnt_of_disjoint J SM (disjoint_of_subset_left hSM dJM.symm), hSJc]
    ring
  · rw [cnt_union _ _ _ d2, cnt_union _ _ _ d1, cnt_of_subset _ SM hSM,
      cnt_of_disjoint _ SL (disjoint_of_subset_left hSL dLM),
      cnt_of_disjoint _ SJ (disjoint_of_subset_left hSJ dJM), hSMc]
    ring

/-! ### Signs -/

theorem near_sign {B s1 s2 : ℤ} (hB : 0 < B) (h1 : B ≤ 2 * |s1|) (h2 : B ≤ 2 * |s2|)
    (h : |s2 - s1| < B) : 0 < s2 ↔ 0 < s1 := by
  rw [abs_lt] at h
  rcases abs_cases s1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases s2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1] at h1 <;> rw [e2] at h2 <;> constructor <;> intro <;> omega

/-- Exchanging `x ∈ A` for `y ∉ A` never changes the sign of a choice. -/
def SwapEq (w : E → ℤ) (N : ℕ) (x y : E) : Prop :=
  ∀ A : Finset E, A.card = N → x ∈ A → y ∉ A →
    (0 < ∑ e ∈ swp A x y, w e ↔ 0 < ∑ e ∈ A, w e)

theorem SwapEq.refl (w : E → ℤ) (N : ℕ) (x : E) : SwapEq w N x x :=
  fun _ _ hx hy => absurd hx hy

theorem SwapEq.symm {w : E → ℤ} {N : ℕ} {x y : E} (h : SwapEq w N x y) : SwapEq w N y x := by
  intro A hA hy hx
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  have h1 : x ∈ swp A y x := mem_insert_self _ _
  have h2 : y ∉ swp A y x := by
    unfold swp
    simp [hne]
  have h3 : swp (swp A y x) x y = A := by
    unfold swp
    rw [erase_insert (fun h => hx (mem_of_mem_erase h)), insert_erase hy]
  have := h (swp A y x) (by rw [card_swp A y x hy hx, hA]) h1 h2
  rw [h3] at this
  exact this.symm

theorem SwapEq.trans {w : E → ℤ} {N : ℕ} {x y z : E} (h1 : SwapEq w N x y)
    (h2 : SwapEq w N y z) : SwapEq w N x z := by
  intro A hA hx hz
  by_cases hxy : y = x
  · subst hxy; exact h2 A hA hx hz
  by_cases hyz : y = z
  · subst hyz; exact h1 A hA hx hz
  have hxz : x ≠ z := fun e => hz (e ▸ hx)
  by_cases hy : y ∈ A
  · have e1 := h2 A hA hy hz
    have hx' : x ∈ swp A y z := by
      unfold swp
      simp [hx, Ne.symm hxy]
    have hy' : y ∉ swp A y z := by
      unfold swp
      simp [hyz]
    have e2 := h1 (swp A y z) (by rw [card_swp A y z hy hz, hA]) hx' hy'
    have e3 : swp (swp A y z) x y = swp A x z := by
      ext e
      unfold swp
      simp only [mem_insert, mem_erase]
      by_cases he1 : e = x <;> by_cases he2 : e = y <;> by_cases he3 : e = z <;> simp_all
    rw [e3] at e2
    exact e2.trans e1
  · have e1 := h1 A hA hx hy
    have hy' : y ∈ swp A x y := mem_insert_self _ _
    have hz' : z ∉ swp A x y := by
      unfold swp
      simp [Ne.symm hyz, hz]
    have e2 := h2 (swp A x y) (by rw [card_swp A x y hx hy, hA]) hy' hz'
    have e3 : swp (swp A x y) y z = swp A x z := by
      unfold swp
      rw [erase_insert (fun h => hy (mem_of_mem_erase h))]
    rw [e3] at e2
    exact e2.trans e1

theorem swapEq_of_near {w : E → ℤ} {N : ℕ} {B : ℤ} (hB : 0 < B)
    (hgood : ∀ A : Finset E, A.card = N → B ≤ 2 * |∑ e ∈ A, w e|) {x y : E}
    (h : |w y - w x| < B) : SwapEq w N x y := by
  intro A hA hx hy
  refine near_sign hB (hgood A hA) (hgood _ (by rw [card_swp A x y hx hy, hA])) ?_
  rw [sum_swp w A x y hx hy]
  have : ∑ e ∈ A, w e - w x + w y - ∑ e ∈ A, w e = w y - w x := by ring
  rw [this]
  exact h

theorem swapEq_of_chain {w : E → ℤ} {N : ℕ} {B : ℤ} (hB : 0 < B)
    (hgood : ∀ A : Finset E, A.card = N → B ≤ 2 * |∑ e ∈ A, w e|) {x y : E}
    (h : Relation.ReflTransGen (fun u v => |w v - w u| < B) x y) : SwapEq w N x y := by
  induction h with
  | refl => exact SwapEq.refl w N x
  | tail _ hbc ih => exact ih.trans (swapEq_of_near hB hgood hbc)

theorem partner (g : E → ℤ) (hg : ∀ e, 0 ≤ g e) (A A' : Finset E)
    (h : ∑ e ∈ A, g e = ∑ e ∈ A', g e) (x : E) (hx : x ∈ A) (hx' : x ∉ A') (hgx : 0 < g x) :
    ∃ y ∈ A', y ∉ A ∧ 0 < g y := by
  have h1 := sum_inter_add_sum_sdiff A A' g
  have h2 := sum_inter_add_sum_sdiff A' A g
  rw [inter_comm] at h2
  have h3 : g x ≤ ∑ e ∈ A \ A', g e :=
    single_le_sum (fun e _ => hg e) (mem_sdiff.mpr ⟨hx, hx'⟩)
  have h4 : 0 < ∑ e ∈ A' \ A, g e := by linarith
  by_contra hcon
  push Not at hcon
  have : ∑ e ∈ A' \ A, g e ≤ 0 :=
    sum_nonpos fun e he => hcon e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  linarith

theorem partner_cnt (P A A' : Finset E) (h : cnt P A = cnt P A') (x : E) (hx : x ∈ A)
    (hx' : x ∉ A') (hxP : x ∈ P) : ∃ y ∈ A', y ∉ A ∧ y ∈ P := by
  obtain ⟨y, hy, hy', hpos⟩ := partner (fun e => if e ∈ P then (1 : ℤ) else 0)
    (fun e => by split <;> norm_num) A A' h x hx hx' (by simp [hxP])
  refine ⟨y, hy, hy', ?_⟩
  by_contra hc
  simp [hc] at hpos

end TournamentPartition
