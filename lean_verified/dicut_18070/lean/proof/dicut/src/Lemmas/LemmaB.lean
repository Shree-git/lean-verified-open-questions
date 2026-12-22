import Lemmas.Core

/-!
# Layers above the central sizes (Lemma B)

From the block structure at level 0 and the score bounds at every level, the index-`s` sets of
sizes `k - g` and `k + 1 + g` have score sum at least `(k - D_g) / 2`, and the index-`(s+1)` sets
have score sum at most `-(k - D_g) / 2`, for every level `g ≤ h`.
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `D_g = D + g² + g`. -/
def Dl (D : ℤ) (g : ℕ) : ℤ := D + (g : ℤ) * g + g

theorem Dl_mono (D : ℤ) {g h : ℕ} (hgh : g ≤ h) : Dl D g ≤ Dl D h := by
  unfold Dl
  have : (g : ℤ) ≤ h := by exact_mod_cast hgh
  have h0 : (0 : ℤ) ≤ g := by positivity
  nlinarith

/-- The context: block structure at level 0 plus the score bounds at every level. -/
structure Ctx (k : ℕ) (D : ℤ) (z : ι → ℤ) (L J : Finset ι) (s : ℕ) : Prop where
  cex : Cex k D z
  disj : Disjoint L J
  card : L.card = J.card + 2 * s + 1
  low : ∀ l ∈ L, z l ≤ D - k
  high : ∀ j ∈ J, (k : ℤ) - D ≤ z j
  midlo : ∀ x, x ∉ L → x ∉ J → -D ≤ z x
  midhi : J.Nonempty → ∀ x, x ∉ L → x ∉ J → z x ≤ D
  a4 : ∀ X : Finset ι, (X.card = k ∨ X.card = k + 1) → (X ∩ L).card = (X ∩ J).card + s →
    (k : ℤ) - D ≤ 2 * ∑ v ∈ X, z v
  hh : ∀ (X : Finset ι) (g : ℕ), (X.card + g = k ∨ X.card = k + 1 + g) →
    (k : ℤ) - Dl D g ≤ 2 * |∑ v ∈ X, z v|

/-- The middle vertices. -/
def mids (L J : Finset ι) : Finset ι := univ \ (L ∪ J)

theorem mem_mids {L J : Finset ι} {x : ι} : x ∈ mids L J ↔ x ∉ L ∧ x ∉ J := by
  unfold mids; simp

theorem card_inter_compl (X L : Finset ι) : (Xᶜ ∩ L).card + (X ∩ L).card = L.card := by
  have e1 : Xᶜ ∩ L = L.filter (fun v => v ∉ X) := by ext v; simp [and_comm]
  have e2 : X ∩ L = L.filter (fun v => v ∈ X) := by ext v; simp [and_comm]
  rw [e1, e2, add_comm]
  exact card_filter_add_card_filter_not _

theorem card_split (L J X : Finset ι) (hLJ : Disjoint L J) :
    X.card = (X ∩ L).card + (X ∩ J).card + (X ∩ mids L J).card := by
  have h1 := card_sdiff_add_card_inter X (L ∪ J)
  have e1 : X \ (L ∪ J) = X ∩ mids L J := by ext v; simp [mids]
  have e2 : X ∩ (L ∪ J) = (X ∩ L) ∪ (X ∩ J) := inter_union_distrib_left X L J
  have d : Disjoint (X ∩ L) (X ∩ J) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hLJ)
  rw [e1, e2, card_union_of_disjoint d] at h1
  omega

theorem card_mids {k : ℕ} (L J : Finset ι) (hLJ : Disjoint L J)
    (hc : Fintype.card ι = 2 * k + 1) : (mids L J).card + L.card + J.card = 2 * k + 1 := by
  have := card_split L J univ hLJ
  rw [card_univ, hc] at this
  simp only [univ_inter] at this
  omega

theorem sum_compl_eq {z : ι → ℤ} (hz : ∑ v, z v = 0) (X : Finset ι) :
    ∑ v ∈ Xᶜ, z v = -∑ v ∈ X, z v := by
  have := sum_add_sum_compl X z
  linarith

namespace Ctx

variable {k : ℕ} {D : ℤ} {z : ι → ℤ} {L J : Finset ι} {s : ℕ}

theorem compl_idx (c : Ctx k D z L J s) (X : Finset ι)
    (hX : (X ∩ L).card = (X ∩ J).card + s + 1) : (Xᶜ ∩ L).card = (Xᶜ ∩ J).card + s := by
  have h1 := card_inter_compl X L
  have h2 := card_inter_compl X J
  have h3 := c.card
  omega

theorem card_compl' (c : Ctx k D z L J s) (X : Finset ι) : Xᶜ.card + X.card = 2 * k + 1 := by
  rw [card_compl, c.cex.card]
  have := card_le_univ X
  rw [c.cex.card] at this
  omega

/-- Index `s + 1` from index `s` by complementation. -/
theorem upper_of_lower (c : Ctx k D z L J s) (g : ℕ)
    (hP : ∀ X : Finset ι, (X.card + g = k ∨ X.card = k + 1 + g) →
      (X ∩ L).card = (X ∩ J).card + s → (k : ℤ) - Dl D g ≤ 2 * ∑ v ∈ X, z v)
    (X : Finset ι) (hsz : X.card + g = k ∨ X.card = k + 1 + g)
    (hX : (X ∩ L).card = (X ∩ J).card + s + 1) :
    2 * ∑ v ∈ X, z v ≤ -((k : ℤ) - Dl D g) := by
  have hc := c.card_compl' X
  have := hP Xᶜ (by omega) (c.compl_idx X hX)
  rw [sum_compl_eq c.cex.sum] at this
  linarith

theorem a4' (c : Ctx k D z L J s) (X : Finset ι) (hsz : X.card + 0 = k ∨ X.card = k + 1 + 0)
    (hX : (X ∩ L).card = (X ∩ J).card + s) : (k : ℤ) - Dl D 0 ≤ 2 * ∑ v ∈ X, z v := by
  have : Dl D 0 = D := by simp [Dl]
  rw [this]
  exact c.a4 X (by omega) hX

theorem s_le (c : Ctx k D z L J s) : s ≤ k := by
  have := card_le_univ L
  rw [c.cex.card, c.card] at this
  omega

/-- **Lemma B.** -/
theorem layers (c : Ctx k D z L J s) (h : ℕ) (B1 : D + Dl D h < k)
    (B2 : J.card = 0 → ((s : ℤ) + 1) * k < ((k : ℤ) - s) * (k - Dl D h))
    (hk : s + 2 * J.card ≤ k) :
    ∀ g ≤ h, ∀ X : Finset ι, (X.card + g = k ∨ X.card = k + 1 + g) →
      (X ∩ L).card = (X ∩ J).card + s → (k : ℤ) - Dl D g ≤ 2 * ∑ v ∈ X, z v := by
  intro g
  induction g with
  | zero => intro _ X hsz hX; exact c.a4' X hsz hX
  | succ g ih =>
    intro hg X hsz hX
    have ihg := ih (by omega)
    have hhX := c.hh X (g + 1) hsz
    have m1 := Dl_mono D (show g ≤ h by omega)
    have m2 := Dl_mono D hg
    rcases le_or_gt 0 (∑ v ∈ X, z v) with h0 | hneg
    · rw [abs_of_nonneg h0] at hhX; exact hhX
    exfalso
    rw [abs_of_neg hneg] at hhX
    have hsplit := card_split L J X c.disj
    have hqJ : (X ∩ J).card ≤ J.card := card_le_card inter_subset_right
    rcases hsz with hsz | hsz
    · -- add a good middle
      obtain ⟨y, hyM, hyX, hyz⟩ : ∃ y, y ∈ mids L J ∧ y ∉ X ∧ z y < k - Dl D h := by
        have hG : ((mids L J) \ X).card + (X ∩ mids L J).card = (mids L J).card := by
          have := card_sdiff_add_card_inter (mids L J) X
          rw [inter_comm] at this
          exact this
        have hM := card_mids (k := k) L J c.disj c.cex.card
        have hcard := c.card
        rcases J.eq_empty_or_nonempty with hJ | hJ
        · -- few bad middles
          have hJ0 : J.card = 0 := by rw [hJ]; rfl
          obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ι,
              Bad = (mids L J).filter (fun v => (k : ℤ) - Dl D h ≤ z v) := ⟨_, rfl⟩
          have hfew : Bad.card < k - s := by
            by_contra hmany
            push Not at hmany
            obtain ⟨B', hB'sub, hB'c⟩ := exists_subset_card_eq hmany
            obtain ⟨L', hL'sub, hL'c⟩ := exists_subset_card_eq (s := L) (n := s + 1) (by omega)
            have hdis : Disjoint L' B' := by
              rw [disjoint_left]
              intro v hv hv'
              have := hB'sub hv'
              rw [hBad, mem_filter, mem_mids] at this
              exact this.1.1 (hL'sub hv)
            have hXc : (L' ∪ B').card = k + 1 := by
              rw [card_union_of_disjoint hdis, hL'c, hB'c]
              have := c.s_le
              omega
            have hidx : ((L' ∪ B') ∩ L).card = ((L' ∪ B') ∩ J).card + s + 1 := by
              have e1 : (L' ∪ B') ∩ L = L' := by
                ext v
                simp only [mem_inter, mem_union]
                constructor
                · rintro ⟨hv | hv, hvL⟩
                  · exact hv
                  · have := hB'sub hv
                    rw [hBad, mem_filter, mem_mids] at this
                    exact absurd hvL this.1.1
                · intro hv; exact ⟨Or.inl hv, hL'sub hv⟩
              have e2 : (L' ∪ B') ∩ J = ∅ := by rw [hJ, inter_empty]
              rw [e1, e2, hL'c, card_empty]; omega
            have hup := c.upper_of_lower 0 (fun X hs hX => c.a4' X hs hX) (L' ∪ B')
              (by omega) hidx
            rw [sum_union hdis] at hup
            have b1 : ((s : ℤ) + 1) * (-(k : ℤ)) ≤ ∑ v ∈ L', z v := by
              have := card_nsmul_le_sum L' z (-(k : ℤ)) (fun v _ => c.cex.ge v)
              rw [nsmul_eq_mul, hL'c] at this
              push_cast at this
              linarith
            have b2 : ((k : ℤ) - s) * (k - Dl D h) ≤ ∑ v ∈ B', z v := by
              have := card_nsmul_le_sum B' z ((k : ℤ) - Dl D h) (fun v hv => by
                have := hB'sub hv
                rw [hBad, mem_filter] at this
                exact this.2)
              rw [nsmul_eq_mul, hB'c] at this
              have hsk := c.s_le
              push_cast [Nat.cast_sub hsk] at this
              linarith
            have hD0 : Dl D 0 = D := by simp [Dl]
            rw [hD0] at hup
            have := B2 hJ0
            have hkD : D < k := by
              have h0 : (0:ℤ) ≤ h := by positivity
              have : 0 ≤ Dl D h - D := by unfold Dl; nlinarith
              linarith
            nlinarith
          have hGsub : ¬ (mids L J \ X ⊆ Bad) := by
            intro hsub
            have := card_le_card hsub
            omega
          rw [not_subset] at hGsub
          obtain ⟨y, hy, hyB⟩ := hGsub
          rw [mem_sdiff] at hy
          refine ⟨y, hy.1, hy.2, ?_⟩
          by_contra hge
          push Not at hge
          exact hyB (by rw [hBad, mem_filter]; exact ⟨hy.1, hge⟩)
        · have hne : (mids L J \ X).Nonempty := by
            rw [← card_pos]; omega
          obtain ⟨y, hy⟩ := hne
          rw [mem_sdiff] at hy
          refine ⟨y, hy.1, hy.2, ?_⟩
          have := c.midhi hJ y (mem_mids.mp hy.1).1 (mem_mids.mp hy.1).2
          linarith
      have hyL := (mem_mids.mp hyM).1
      have hyJ := (mem_mids.mp hyM).2
      have := ihg (insert y X) (by rw [card_insert_of_notMem hyX]; omega)
        (by rw [insert_inter_of_notMem hyL, insert_inter_of_notMem hyJ]; exact hX)
      rw [sum_insert hyX] at this
      linarith
    · -- remove a middle
      have hne : (X ∩ mids L J).Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨y, hy⟩ := hne
      rw [mem_inter] at hy
      have hyL := (mem_mids.mp hy.2).1
      have hyJ := (mem_mids.mp hy.2).2
      have hidx : (X.erase y ∩ L).card = (X.erase y ∩ J).card + s := by
        rw [erase_inter, erase_inter, erase_eq_of_notMem (fun h => hyL (mem_inter.mp h).2),
          erase_eq_of_notMem (fun h => hyJ (mem_inter.mp h).2)]
        exact hX
      have := ihg (X.erase y) (by rw [card_erase_of_mem hy.1]; omega) hidx
      have e := add_sum_erase X z hy.1
      have := c.midlo y hyL hyJ
      linarith

end Ctx

end TournamentPartition
