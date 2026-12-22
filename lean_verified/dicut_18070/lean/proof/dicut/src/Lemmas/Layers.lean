import Lemmas.Swap
import Lemmas.OrderStat

/-!
# The sign of a choice depends only on its profile, and the central layers
-/

namespace TournamentPartition

open Finset

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Choices with the same numbers of elements in `L` and in `J` have the same sign. -/
theorem same_profile {w : E → ℤ} {N : ℕ} (L J : Finset E) (hLJ : Disjoint L J)
    (hL : ∀ x ∈ L, ∀ y ∈ L, SwapEq w N x y) (hJ : ∀ x ∈ J, ∀ y ∈ J, SwapEq w N x y)
    (hM : ∀ x, x ∉ L → x ∉ J → ∀ y, y ∉ L → y ∉ J → SwapEq w N x y) :
    ∀ (n : ℕ) (A A' : Finset E), (A \ A').card = n → A.card = N → A'.card = N →
      cnt L A = cnt L A' → cnt J A = cnt J A' →
      (0 < ∑ e ∈ A, w e ↔ 0 < ∑ e ∈ A', w e) := by
  intro n
  induction n with
  | zero =>
    intro A A' hn hA hA' _ _
    have hsub : A ⊆ A' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    have : A = A' := eq_of_subset_of_card_le hsub (by rw [hA, hA'])
    rw [this]
  | succ n ih =>
    intro A A' hn hA hA' hcL hcJ
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨hxA, hxA'⟩ := mem_sdiff.mp hx
    have hcM : cnt (L ∪ J)ᶜ A = cnt (L ∪ J)ᶜ A' := by
      have h1 := cnt_mid L J A hLJ
      have h2 := cnt_mid L J A' hLJ
      rw [hA] at h1
      rw [hA'] at h2
      linarith
    -- a partner of the same class
    have hy : ∃ y ∈ A', y ∉ A ∧ SwapEq w N x y ∧ cnt L (swp A x y) = cnt L A ∧
        cnt J (swp A x y) = cnt J A := by
      by_cases hxL : x ∈ L
      · obtain ⟨y, hy, hy', hyL⟩ := partner_cnt L A A' hcL x hxA hxA' hxL
        have hxJ : x ∉ J := disjoint_left.mp hLJ hxL
        have hyJ : y ∉ J := disjoint_left.mp hLJ hyL
        refine ⟨y, hy, hy', hL x hxL y hyL, ?_, ?_⟩
        · rw [cnt_swp L A x y hxA hy']; simp [hxL, hyL]
        · rw [cnt_swp J A x y hxA hy']; simp [hxJ, hyJ]
      · by_cases hxJ : x ∈ J
        · obtain ⟨y, hy, hy', hyJ⟩ := partner_cnt J A A' hcJ x hxA hxA' hxJ
          have hyL : y ∉ L := fun h => disjoint_left.mp hLJ h hyJ
          refine ⟨y, hy, hy', hJ x hxJ y hyJ, ?_, ?_⟩
          · rw [cnt_swp L A x y hxA hy']; simp [hxL, hyL]
          · rw [cnt_swp J A x y hxA hy']; simp [hxJ, hyJ]
        · have hxM : x ∈ (L ∪ J)ᶜ := by simp [hxL, hxJ]
          obtain ⟨y, hy, hy', hyM⟩ := partner_cnt _ A A' hcM x hxA hxA' hxM
          have hyL : y ∉ L := fun h => (mem_compl.mp hyM) (mem_union_left _ h)
          have hyJ : y ∉ J := fun h => (mem_compl.mp hyM) (mem_union_right _ h)
          refine ⟨y, hy, hy', hM x hxL hxJ y hyL hyJ, ?_, ?_⟩
          · rw [cnt_swp L A x y hxA hy']; simp [hxL, hyL]
          · rw [cnt_swp J A x y hxA hy']; simp [hxJ, hyJ]
    obtain ⟨y, hyA', hyA, hsw, h1, h2⟩ := hy
    have hcard : (swp A x y).card = N := by rw [card_swp A x y hxA hyA, hA]
    have hsd : swp A x y \ A' = (A \ A').erase x := by
      ext e
      unfold swp
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h3, h4⟩, h5⟩
        · exact absurd hyA' h5
        · exact ⟨h3, h4, h5⟩
      · rintro ⟨h3, h4, h5⟩
        exact ⟨Or.inr ⟨h3, h4⟩, h5⟩
    have hn' : (swp A x y \ A').card = n := by
      rw [hsd, card_erase_of_mem hx, hn]
      rfl
    have e1 := hsw A hA hxA hyA
    have e2 := ih (swp A x y) A' hn' hcard hA' (by rw [h1, hcL]) (by rw [h2, hcJ])
    exact e1.symm.trans e2

/-- One step along a layer: one more low and one more high element. -/
theorem layer_step {w : E → ℤ} {N : ℕ} {B : ℤ} (hB : 0 < B)
    (hgood : ∀ A : Finset E, A.card = N → B ≤ 2 * |∑ e ∈ A, w e|)
    (L J : Finset E) (hLJ : Disjoint L J) (d0 : E) (hd0L : d0 ∉ L) (hd0J : d0 ∉ J)
    (hMd : ∀ x, x ∉ L → x ∉ J → SwapEq w N x d0)
    (hdbl : ∀ l ∈ L, ∀ j ∈ J, ∀ x, x ∉ L → x ∉ J → x ≠ d0 → |w l + w j - w d0 - w x| < B)
    (A : Finset E) (hA : A.card = N) (h2 : 2 ≤ cnt (L ∪ J)ᶜ A) (hl : cnt L A < L.card)
    (hj : cnt J A < J.card) :
    ∃ A' : Finset E, A'.card = N ∧ cnt L A' = cnt L A + 1 ∧ cnt J A' = cnt J A + 1 ∧
      (0 < ∑ e ∈ A', w e ↔ 0 < ∑ e ∈ A, w e) := by
  -- two distinct middle elements of `A`
  obtain ⟨x1, hx1A, hx1M⟩ := exists_mem_of_cnt_pos (L ∪ J)ᶜ A (by omega)
  have hx1L : x1 ∉ L := fun h => (mem_compl.mp hx1M) (mem_union_left _ h)
  have hx1J : x1 ∉ J := fun h => (mem_compl.mp hx1M) (mem_union_right _ h)
  have her : cnt (L ∪ J)ᶜ (A.erase x1) = cnt (L ∪ J)ᶜ A - 1 := by
    have := add_sum_erase A (fun e => if e ∈ (L ∪ J)ᶜ then (1 : ℤ) else 0) hx1A
    unfold cnt
    simp only [hx1M, if_true] at this
    linarith
  obtain ⟨x2, hx2A', hx2M⟩ := exists_mem_of_cnt_pos (L ∪ J)ᶜ (A.erase x1) (by omega)
  have hx2ne : x2 ≠ x1 := (mem_erase.mp hx2A').1
  have hx2A : x2 ∈ A := (mem_erase.mp hx2A').2
  have hx2L : x2 ∉ L := fun h => (mem_compl.mp hx2M) (mem_union_left _ h)
  have hx2J : x2 ∉ J := fun h => (mem_compl.mp hx2M) (mem_union_right _ h)
  -- reduce to `d0 ∈ A`
  have key : ∃ A1 : Finset E, A1.card = N ∧ cnt L A1 = cnt L A ∧ cnt J A1 = cnt J A ∧
      (0 < ∑ e ∈ A1, w e ↔ 0 < ∑ e ∈ A, w e) ∧ d0 ∈ A1 ∧
      ∃ x ∈ A1, x ∉ L ∧ x ∉ J ∧ x ≠ d0 := by
    by_cases hd : d0 ∈ A
    · refine ⟨A, hA, rfl, rfl, Iff.rfl, hd, ?_⟩
      by_cases h : x1 = d0
      · exact ⟨x2, hx2A, hx2L, hx2J, fun h' => hx2ne (h'.trans h.symm)⟩
      · exact ⟨x1, hx1A, hx1L, hx1J, h⟩
    · refine ⟨swp A x1 d0, by rw [card_swp A x1 d0 hx1A hd, hA], ?_, ?_,
        hMd x1 hx1L hx1J A hA hx1A hd, mem_insert_self _ _, x2, ?_, hx2L, hx2J, ?_⟩
      · rw [cnt_swp L A x1 d0 hx1A hd]; simp [hx1L, hd0L]
      · rw [cnt_swp J A x1 d0 hx1A hd]; simp [hx1J, hd0J]
      · unfold swp
        exact mem_insert_of_mem (mem_erase.mpr ⟨hx2ne, hx2A⟩)
      · exact fun h => hd (h ▸ hx2A)
  obtain ⟨A1, hA1, hc1, hc2, hs1, hd, x, hxA1, hxL, hxJ, hxd⟩ := key
  obtain ⟨l, hlL, hlA⟩ := exists_spare L A1 (by rw [hc1]; exact hl)
  obtain ⟨j, hjJ, hjA⟩ := exists_spare J A1 (by rw [hc2]; exact hj)
  have hlJ : l ∉ J := disjoint_left.mp hLJ hlL
  have hjL : j ∉ L := fun h => disjoint_left.mp hLJ h hjJ
  have hlj : j ≠ l := fun h => hjL (h ▸ hlL)
  have hA2 : (swp A1 d0 l).card = N := by rw [card_swp A1 d0 l hd hlA, hA1]
  have hx2 : x ∈ swp A1 d0 l := by
    unfold swp
    exact mem_insert_of_mem (mem_erase.mpr ⟨hxd, hxA1⟩)
  have hj2 : j ∉ swp A1 d0 l := by
    unfold swp
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨hlj, fun _ => hjA⟩
  refine ⟨swp (swp A1 d0 l) x j, by rw [card_swp _ x j hx2 hj2, hA2], ?_, ?_, ?_⟩
  · rw [cnt_swp L _ x j hx2 hj2, cnt_swp L A1 d0 l hd hlA, hc1]
    simp [hxL, hjL, hd0L, hlL]
  · rw [cnt_swp J _ x j hx2 hj2, cnt_swp J A1 d0 l hd hlA, hc2]
    simp [hxJ, hjJ, hd0J, hlJ]
  · refine Iff.trans ?_ hs1
    refine near_sign hB (hgood A1 hA1) (hgood _ (by rw [card_swp _ x j hx2 hj2, hA2])) ?_
    rw [sum_swp w _ x j hx2 hj2, sum_swp w A1 d0 l hd hlA]
    have := hdbl l hlL j hjJ x hxL hxJ hxd
    have e : ∑ e ∈ A1, w e - w d0 + w l - w x + w j - ∑ e ∈ A1, w e
        = w l + w j - w d0 - w x := by ring
    rw [e]
    exact this

/-- The sign is constant along a layer. -/
theorem layer_const {w : E → ℤ} {N : ℕ} {B : ℤ} (hB : 0 < B)
    (hgood : ∀ A : Finset E, A.card = N → B ≤ 2 * |∑ e ∈ A, w e|)
    (L J : Finset E) (hLJ : Disjoint L J) (d0 : E) (hd0L : d0 ∉ L) (hd0J : d0 ∉ J)
    (hL : ∀ x ∈ L, ∀ y ∈ L, SwapEq w N x y) (hJ : ∀ x ∈ J, ∀ y ∈ J, SwapEq w N x y)
    (hMd : ∀ x, x ∉ L → x ∉ J → SwapEq w N x d0)
    (hdbl : ∀ l ∈ L, ∀ j ∈ J, ∀ x, x ∉ L → x ∉ J → x ≠ d0 → |w l + w j - w d0 - w x| < B) :
    ∀ (d : ℕ) (A A' : Finset E), A.card = N → A'.card = N → cnt J A' = cnt J A + d →
      cnt L A' = cnt L A + d → (0 < ∑ e ∈ A, w e ↔ 0 < ∑ e ∈ A', w e) := by
  have hM : ∀ x, x ∉ L → x ∉ J → ∀ y, y ∉ L → y ∉ J → SwapEq w N x y :=
    fun x hx hx' y hy hy' => (hMd x hx hx').trans (hMd y hy hy').symm
  intro d
  induction d with
  | zero =>
    intro A A' hA hA' h1 h2
    exact same_profile L J hLJ hL hJ hM _ A A' rfl hA hA' (by simpa using h2.symm)
      (by simpa using h1.symm)
  | succ d ih =>
    intro A A' hA hA' h1 h2
    have m1 := cnt_mid L J A hLJ
    have m2 := cnt_mid L J A' hLJ
    rw [hA] at m1
    rw [hA'] at m2
    have n1 := cnt_nonneg (L ∪ J)ᶜ A'
    have l1 := cnt_le L A'
    have l2 := cnt_le J A'
    push_cast at h1 h2
    obtain ⟨A1, hA1, c1, c2, hs⟩ := layer_step hB hgood L J hLJ d0 hd0L hd0J hMd hdbl A hA
      (by omega) (by omega) (by omega)
    have := ih A1 A' hA1 hA' (by rw [c2]; omega) (by rw [c1]; omega)
    exact hs.symm.trans this

/-- **Central layers.**  If the low class is at least as large as the high class, then it is
larger by an odd number `2s + 1`, and every choice of index `s` has a positive sum. -/
theorem central_layers {w : E → ℤ} {N : ℕ} {B : ℤ} (hE : Fintype.card E = 2 * N)
    (hw : ∑ e, w e = 0) (hB : 0 < B)
    (hgood : ∀ A : Finset E, A.card = N → B ≤ 2 * |∑ e ∈ A, w e|)
    (L J : Finset E) (hLJ : Disjoint L J) (hle : J.card ≤ L.card)
    (d0 : E) (hd0L : d0 ∉ L) (hd0J : d0 ∉ J)
    (hLt : ∀ x ∈ L, ∀ y ∈ L, |w y - w x| < B) (hJt : ∀ x ∈ J, ∀ y ∈ J, |w y - w x| < B)
    (hMc : ∀ x, x ∉ L → x ∉ J → Relation.ReflTransGen (fun u v => |w v - w u| < B) x d0)
    (hM2 : ∃ x, x ∉ L ∧ x ∉ J ∧ x ≠ d0)
    (hstrict : ∀ l ∈ L, ∀ x, x ∉ L → x ∉ J → w l < w x)
    (hdbl : ∀ l ∈ L, ∀ j ∈ J, ∀ x, x ∉ L → x ∉ J → x ≠ d0 → |w l + w j - w d0 - w x| < B) :
    ∃ s : ℕ, L.card = J.card + 2 * s + 1 ∧
      ∀ A : Finset E, A.card = N → cnt L A = cnt J A + s → B ≤ 2 * ∑ e ∈ A, w e := by
  have hL : ∀ x ∈ L, ∀ y ∈ L, SwapEq w N x y :=
    fun x hx y hy => swapEq_of_near hB hgood (hLt x hx y hy)
  have hJ : ∀ x ∈ J, ∀ y ∈ J, SwapEq w N x y :=
    fun x hx y hy => swapEq_of_near hB hgood (hJt x hx y hy)
  have hMd : ∀ x, x ∉ L → x ∉ J → SwapEq w N x d0 :=
    fun x hx hx' => swapEq_of_chain hB hgood (hMc x hx hx')
  have hconst := layer_const hB hgood L J hLJ d0 hd0L hd0J hL hJ hMd hdbl
  -- complements
  have hcompl_card : ∀ A : Finset E, A.card = N → Aᶜ.card = N := by
    intro A hA
    rw [card_compl, hE, hA]
    omega
  have hcompl_sum : ∀ A : Finset E, ∑ e ∈ Aᶜ, w e = - ∑ e ∈ A, w e := by
    intro A
    have := sum_add_sum_compl A w
    linarith
  -- sizes
  have hMcard : (L ∪ J).card + ((L ∪ J)ᶜ).card = 2 * N := by
    rw [card_add_card_compl, hE]
  rw [card_union_of_disjoint hLJ] at hMcard
  have hM2' : 2 ≤ ((L ∪ J)ᶜ).card := by
    obtain ⟨x, hx1, hx2, hx3⟩ := hM2
    have h1 : ({d0, x} : Finset E) ⊆ (L ∪ J)ᶜ := by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · simp [hd0L, hd0J]
      · rw [mem_singleton] at he
        subst he
        simp [hx1, hx2]
    have h2 : ({d0, x} : Finset E).card = 2 := card_pair (Ne.symm hx3)
    have := card_le_card h1
    omega
  obtain ⟨a, ha⟩ : ∃ a, a = L.card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = J.card := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = ((L ∪ J)ᶜ).card := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hmm] at hMcard
  rw [← hmm] at hM2'
  rw [← ha, ← hb] at hle
  obtain ⟨s, hs⟩ : ∃ s, s = (a - b) / 2 := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = b / 2 := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = N - s - 2 * q0 := ⟨_, rfl⟩
  obtain ⟨A0, hA0, hA0L, hA0J, hA0M⟩ := exists_choice L J hLJ (s + q0) q0 t0
    (by omega) (by omega) (by omega)
  have hA0' : A0.card = N := by omega
  have hnz : ∀ A : Finset E, A.card = N → (∑ e ∈ A, w e ≠ 0) := by
    intro A hA h0
    have := hgood A hA
    rw [h0] at this
    simp at this
    omega
  rcases Nat.even_or_odd (a - b) with hev | hodd
  · exfalso
    obtain ⟨c, hc⟩ := hev
    have h1 := hconst (b - 2 * q0) A0 A0ᶜ hA0' (hcompl_card A0 hA0')
      (by rw [cnt_compl, hA0J, ← hb]; omega)
      (by rw [cnt_compl, hA0L, ← ha]; push_cast; omega)
    rw [hcompl_sum] at h1
    have := hnz A0 hA0'
    omega
  · obtain ⟨c, hc⟩ := hodd
    refine ⟨s, by rw [← ha, ← hb]; omega, ?_⟩
    -- the choice `A0` is positive
    have hpos0 : 0 < ∑ e ∈ A0, w e := by
      obtain ⟨x, hxA, hxM⟩ := exists_mem_of_cnt_pos _ A0 (by rw [hA0M]; exact_mod_cast (by omega : 0 < t0))
      have hxL : x ∉ L := fun h => (mem_compl.mp hxM) (mem_union_left _ h)
      have hxJ : x ∉ J := fun h => (mem_compl.mp hxM) (mem_union_right _ h)
      obtain ⟨l, hlL, hlA⟩ := exists_spare L A0 (by rw [hA0L, ← ha]; exact_mod_cast (by omega : s + q0 < a))
      have hlJ : l ∉ J := disjoint_left.mp hLJ hlL
      have hA1 : (swp A0 x l).card = N := by rw [card_swp A0 x l hxA hlA, hA0']
      have hsum := sum_swp w A0 x l hxA hlA
      have hlt := hstrict l hlL x hxL hxJ
      have h1 := hconst (b - 2 * q0) A0 (swp A0 x l)ᶜ hA0' (hcompl_card _ hA1)
        (by rw [cnt_compl, cnt_swp J A0 x l hxA hlA, hA0J, ← hb]; simp only [hxJ, hlJ, if_false]
            omega)
        (by rw [cnt_compl, cnt_swp L A0 x l hxA hlA, hA0L, ← ha]; simp only [hxL, hlL, if_false, if_true]
            push_cast; omega)
      rw [hcompl_sum] at h1
      have := hnz _ hA1
      by_contra hneg
      omega
    intro A hA hidx
    have m1 := cnt_nonneg J A
    have hsign : 0 < ∑ e ∈ A, w e := by
      rcases le_total (cnt J A) q0 with h | h
      · obtain ⟨d, hd⟩ := Int.le.dest h
        exact (hconst d A A0 hA hA0' (by rw [hA0J]; omega) (by rw [hA0L, hidx]; push_cast; omega)).mpr hpos0
      · obtain ⟨d, hd⟩ := Int.le.dest h
        exact (hconst d A0 A hA0' hA (by rw [hA0J]; omega) (by rw [hA0L, hidx]; push_cast; omega)).mp hpos0
    have := hgood A hA
    rw [abs_of_pos hsign] at this
    exact this

end TournamentPartition
