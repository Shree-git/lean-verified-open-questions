import Lemmas.Conclude
import Lemmas.Summary
import Lemmas.Lower
import Lemmas.TreeDefs
import Lemmas.CheckSound

/-!
# Soundness of the box-tree checker

If `allOK k D (allPairs D) ts = true` then no context `Ctx k D z L J s` exists.  (AI checks only.)
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem leastC_eq (r A t : ℤ) : Check.leastC r A t = least r A t := rfl

theorem least_succ (r A t : ℤ) (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    least r A t ≤ least r (A + 1) t := by
  unfold least
  rw [if_neg (ne_of_gt hr), if_neg (ne_of_gt hr)]
  have hd := Int.emod_add_mul_ediv A r
  have hu0 := Int.emod_nonneg A (ne_of_gt hr)
  have hu1 := Int.emod_lt_of_pos A hr
  obtain ⟨v, hv⟩ : ∃ v, v = A / r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = A % r := ⟨_, rfl⟩
  rw [← hv, ← hu] at hd
  rw [← hu] at hu0 hu1
  have eA : A - A / r * r = u := by rw [← hv]; linarith [mul_comm r v]
  rw [eA, ← hv]
  rcases lt_or_eq_of_le (show u + 1 ≤ r by omega) with h1 | h1
  · have hq : (A + 1) / r = v ∧ (A + 1) % r = u + 1 :=
      (Int.ediv_emod_unique hr).mpr ⟨by linarith, by omega, h1⟩
    have e1 : A + 1 - (A + 1) / r * r = u + 1 := by rw [hq.1]; linarith [mul_comm r v]
    rw [e1, hq.1]
    have := max_le_max (le_refl (0 : ℤ)) (show t - r + u ≤ t - r + (u + 1) by linarith)
    linarith
  · have hq : (A + 1) / r = v + 1 ∧ (A + 1) % r = 0 :=
      (Int.ediv_emod_unique hr).mpr ⟨by linarith, le_refl _, hr⟩
    have e1 : A + 1 - (A + 1) / r * r = 0 := by rw [hq.1]; linarith [mul_comm r v]
    rw [e1, hq.1]
    have m1 : max 0 (t - r + u) ≤ t := max_le ht0 (by linarith)
    have m2 := le_max_left (0 : ℤ) (t - r + 0)
    nlinarith

theorem least_mono (r A A' t : ℤ) (hr : 0 ≤ r) (ht0 : 0 ≤ t) (htr : t ≤ r) (hA : A ≤ A') :
    least r A t ≤ least r A' t := by
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0; simp [least]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hA' : A' = A + n := by omega
  subst hA'
  clear hn hA
  induction n with
  | zero => simp
  | succ n ih =>
    have := least_succ r (A + n) t h0 ht0 htr
    push_cast
    rw [← add_assoc]
    exact le_trans ih this

/-- `blocks_bound` for a set of a fixed size `x` and an arbitrary bound `B`. -/
theorem blocks_bound_x {k : ℕ} {D : ℤ} {z : ι → ℤ} (hc : Cex k D z) (L J : Finset ι) (s : ℕ)
    (hdisj : Disjoint L J) (hcard : L.card = J.card + 2 * s + 1) (x : ℕ) (B : ℤ)
    (hX : ∀ X : Finset ι, X.card = x → (X ∩ L).card = (X ∩ J).card + s → B ≤ 2 * ∑ v ∈ X, z v)
    (q t : ℕ) (hq : q ≤ J.card) (ht : s + 2 * q + t = x)
    (htm : t + L.card + J.card ≤ 2 * k + 1) :
    B ≤ 2 * (-(s : ℤ) * k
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
  have hXc : (TL ∪ J \ TJ ∪ TM).card = x := by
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
  have key := hX (TL ∪ J \ TJ ∪ TM) hXc hidx
  rw [sum_union d2, sum_union d1] at key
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

theorem foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) (l : List α) (init : β)
    (h0 : P init) (hs : ∀ acc x, P acc → P (f acc x)) : P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih _ (hs _ _ h0)

theorem Hmax_spec (k D a b : ℕ) :
    Check.Hmax k D a b = 0 ∨ (Check.lvlOK k D ((a - b - 1) / 2) b (Check.Hmax k D a b) = true ∧
      (b ≠ 0 → (a - b - 1) / 2 + 2 * b ≤ k)) := by
  unfold Check.Hmax
  by_cases hb : (b ≠ 0 && decide (k < (a - b - 1) / 2 + 2 * b)) = true
  · rw [if_pos hb]; exact Or.inl rfl
  · rw [if_neg hb]
    have hb' : b ≠ 0 → (a - b - 1) / 2 + 2 * b ≤ k := by
      intro h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      omega
    refine foldl_inv _ (fun acc : ℕ × Bool => acc.1 = 0 ∨
      (Check.lvlOK k D ((a - b - 1) / 2) b acc.1 = true ∧ (b ≠ 0 → (a - b - 1) / 2 + 2 * b ≤ k)))
      _ _ (Or.inl rfl) ?_
    intro acc h hP
    split_ifs with h1
    · simp only [Bool.and_eq_true] at h1
      exact Or.inr ⟨h1.2, hb'⟩
    · exact hP

theorem go_sound (k D a b H : ℕ) (L0 H0 : ℤ)
    (hleaf : ∀ L1 L2 H1 H2 code, Check.leafOK k D a b H L1 L2 H1 H2 code = true →
      L1 ≤ L0 → L0 ≤ L2 → H1 ≤ H0 → H0 ≤ H2 → False) :
    ∀ f ts L1 L2 H1 H2 r, Check.go k D a b H f ts L1 L2 H1 H2 = some r →
      L1 ≤ L0 → L0 ≤ L2 → H1 ≤ H0 → H0 ≤ H2 → False := by
  intro f
  induction f with
  | zero => intro ts L1 L2 H1 H2 r h; simp [Check.go] at h
  | succ f ih =>
    intro ts L1 L2 H1 H2 r h hl1 hl2 hh1 hh2
    cases ts with
    | nil => simp [Check.go] at h
    | cons c rest =>
      simp only [Check.go] at h
      by_cases hc : c = 0
      · rw [if_pos hc] at h
        by_cases hs : H2 - H1 ≤ L2 - L1
        · rw [if_pos hs] at h
          split at h
          next r1 hg =>
            rcases le_or_gt L0 ((L1 + L2) / 2) with hm | hm
            · exact ih _ _ _ _ _ _ hg hl1 hm hh1 hh2
            · exact ih _ _ _ _ _ _ h (by omega) hl2 hh1 hh2
          next => simp at h
        · rw [if_neg hs] at h
          split at h
          next r1 hg =>
            rcases le_or_gt H0 ((H1 + H2) / 2) with hm | hm
            · exact ih _ _ _ _ _ _ hg hl1 hl2 hh1 hm
            · exact ih _ _ _ _ _ _ h hl1 hl2 (by omega) hh2
          next => simp at h
      · rw [if_neg hc] at h
        by_cases hlf : Check.leafOK k D a b H L1 L2 H1 H2 (c - 1) = true
        · exact hleaf _ _ _ _ _ hlf hl1 hl2 hh1 hh2
        · rw [if_neg hlf] at h; simp at h

theorem mem_allPairs (D a b : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 2 * D + 1) (h3 : b < a)
    (h4 : (a - b) % 2 = 1) : (a, b) ∈ Check.allPairs D := by
  simp only [Check.allPairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨a - 1, by omega, b, by omega, ?_⟩
  have : a - 1 + 1 = a := by omega
  simp [this, h4]

theorem allOK_sound (k D : ℕ) (ps : List (ℕ × ℕ)) (ts : List (List ℕ))
    (h : Check.allOK k D ps ts = true) : ∀ p ∈ ps, ∃ t, Check.checkTree k D p.1 p.2 t = true := by
  induction ps generalizing ts with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    cases ts with
    | nil => simp [Check.allOK] at h
    | cons t ts =>
      intro q hq
      simp only [Check.allOK, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨t, h.1⟩
      · exact ih ts h.2 q hq

theorem checkTree_sound (k D a b : ℕ) (t : List ℕ) (h : Check.checkTree k D a b t = true) :
    ∃ r, Check.go k D a b (Check.Hmax k D a b) (t.length + 1) t ((a * (a - 1) / 2 : ℕ) : ℤ)
      ((a * D : ℕ) : ℤ) ((b * (b - 1) / 2 : ℕ) : ℤ) ((b * D : ℕ) : ℤ) = some r := by
  unfold Check.checkTree at h
  split at h
  next heq => exact ⟨_, heq⟩
  next => simp at h

namespace Ctx

variable {k Dn : ℕ} {z : ι → ℤ} {L J : Finset ι} {s : ℕ}

theorem leaf_sound (c : Ctx k (Dn : ℤ) z L J s) (H : ℕ)
    (hH : H = 0 ∨ (Check.lvlOK k Dn s J.card H = true ∧ (J.card ≠ 0 → s + 2 * J.card ≤ k)))
    (L1 L2 H1 H2 : ℤ) (code : ℕ)
    (hl : Check.leafOK k Dn L.card J.card H L1 L2 H1 H2 code = true)
    (h1 : L1 ≤ ∑ v ∈ L, ((k : ℤ) + z v)) (h2 : ∑ v ∈ L, ((k : ℤ) + z v) ≤ L2)
    (h3 : H1 ≤ ∑ v ∈ J, ((k : ℤ) - z v)) (h4 : ∑ v ∈ J, ((k : ℤ) - z v) ≤ H2) : False := by
  have hcard := c.card
  have hs : (L.card - J.card - 1) / 2 = s := by omega
  simp only [Check.leafOK, Bool.and_eq_true, decide_eq_true_eq, hs, leastC_eq] at hl
  generalize code / 64 / 2 = h at hl
  generalize code / 64 % 2 = side at hl
  generalize code % 64 = q at hl
  obtain ⟨⟨⟨⟨⟨hhH, hqb⟩, hsq⟩, hc0⟩, hcm⟩, hlt⟩ := hl
  obtain ⟨x, hxe, hxs⟩ : ∃ x : ℕ, (if side = 0 then (k : ℤ) - (h : ℕ) else (k : ℤ) + 1 + (h : ℕ))
      = x ∧ (x + h = k ∨ x = k + 1 + h) := by
    by_cases hsd : side = 0
    · have hc0' := hc0
      rw [if_pos hsd] at hc0'
      have hhk : h ≤ k := by omega
      refine ⟨k - h, ?_, Or.inl (by omega)⟩
      rw [if_pos hsd]; push_cast [hhk]; ring
    · refine ⟨k + 1 + h, ?_, Or.inr rfl⟩
      rw [if_neg hsd]; push_cast; ring
  rw [hxe] at hc0 hcm hlt
  obtain ⟨t, htE⟩ := Int.eq_ofNat_of_zero_le hc0
  rw [htE] at hcm hlt
  have hxt : s + 2 * q + t = x := by omega
  have htm : t + L.card + J.card ≤ 2 * k + 1 := by omega
  have hX : ∀ X : Finset ι, X.card = x → (X ∩ L).card = (X ∩ J).card + s →
      (k : ℤ) - Dl (Dn : ℤ) h ≤ 2 * ∑ v ∈ X, z v := by
    intro X hXc hidx
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      exact c.a4' X (by omega) hidx
    · rcases hH with hH0 | ⟨hlv, hkb⟩
      · omega
      simp only [Check.lvlOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hlv
      obtain ⟨B1, B2⟩ := hlv
      have hk : s + 2 * J.card ≤ k := by
        by_cases hb : J.card = 0
        · rw [hb]; have := c.s_le; omega
        · exact hkb hb
      refine c.layers H (by unfold Dl; exact B1) (fun hb0 => ?_) hk h hhH X (by omega) hidx
      rcases B2 with hb | hb
      · exact absurd hb0 hb
      · unfold Dl; exact hb
  have bb := blocks_bound_x c.cex L J s c.disj c.card x _ hX q t hqb hxt htm
  have hq0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hqJ : (q : ℤ) ≤ J.card := by exact_mod_cast hqb
  have hsqa : (s : ℤ) + q ≤ L.card := by exact_mod_cast hsq
  have m1 := least_mono (L.card : ℤ) (∑ v ∈ L, ((k : ℤ) + z v)) L2 ((s : ℤ) + q)
    (Int.natCast_nonneg _) (by linarith) hsqa h2
  have m2 := least_mono (J.card : ℤ) (∑ v ∈ J, ((k : ℤ) - z v)) H2 ((J.card : ℤ) - q)
    (Int.natCast_nonneg _) (by linarith) (by linarith) h4
  have m3 := least_mono ((2 * k + 1 : ℤ) - L.card - J.card)
    (((L.card : ℤ) - J.card) * k - ∑ v ∈ L, ((k : ℤ) + z v) + ∑ v ∈ J, ((k : ℤ) - z v))
    (((L.card : ℤ) - J.card) * k - L1 + H2) t
    (by have : (0 : ℤ) ≤ t := Int.natCast_nonneg t
        linarith) (Int.natCast_nonneg t) hcm (by linarith)
  unfold Dl at bb
  linarith

theorem no_ctx_tree (c : Ctx k (Dn : ℤ) z L J s) (ts : List (List ℕ))
    (htr : Check.allOK k Dn (Check.allPairs Dn) ts = true) : False := by
  have hcard := c.card
  have hs : (L.card - J.card - 1) / 2 = s := by omega
  have hLlo := c.cex.lo L
  have hJlo := c.cex.hi J
  rw [Nat.choose_two_right] at hLlo hJlo
  have hLup : ∑ v ∈ L, ((k : ℤ) + z v) ≤ ((L.card * Dn : ℕ) : ℤ) := by
    have := sum_le_card_nsmul L (fun v => (k : ℤ) + z v) (Dn : ℤ)
      (fun v hv => by have := c.low v hv; linarith)
    rw [nsmul_eq_mul] at this
    push_cast; exact this
  have hJup : ∑ v ∈ J, ((k : ℤ) - z v) ≤ ((J.card * Dn : ℕ) : ℤ) := by
    have := sum_le_card_nsmul J (fun v => (k : ℤ) - z v) (Dn : ℤ)
      (fun v hv => by have := c.high v hv; linarith)
    rw [nsmul_eq_mul] at this
    push_cast; exact this
  have ha : L.card ≤ 2 * Dn + 1 := by
    have htwo := two_mul_choose_two L.card
    rw [Nat.choose_two_right] at htwo
    have hp : (0 : ℤ) < L.card := by
      have : 0 < L.card := by omega
      exact_mod_cast this
    have e : ((L.card * Dn : ℕ) : ℤ) = (L.card : ℤ) * Dn := by push_cast; ring
    have : (L.card : ℤ) * (L.card - 1) ≤ (L.card : ℤ) * (2 * Dn) := by linarith
    have := le_of_mul_le_mul_left this hp
    have : (L.card : ℤ) ≤ 2 * Dn + 1 := by linarith
    exact_mod_cast this
  have hmem := mem_allPairs Dn L.card J.card (by omega) ha (by omega) (by omega)
  obtain ⟨t, ht⟩ := allOK_sound k Dn _ ts htr _ hmem
  obtain ⟨r, hr⟩ := checkTree_sound _ _ _ _ _ ht
  have hHs := Hmax_spec k Dn L.card J.card
  rw [hs] at hHs
  exact go_sound k Dn L.card J.card _ _ _
    (fun L1 L2 H1 H2 code hl e1 e2 e3 e4 => c.leaf_sound _ hHs L1 L2 H1 H2 code hl e1 e2 e3 e4)
    _ _ _ _ _ _ _ hr hLlo hLup hJlo hJup

end Ctx

theorem lower_of_noctx (k : ℕ) (hD0 : 0 ≤ (E k : ℤ) - 2) (hkD : 2 * ((E k : ℤ) - 2) < k)
    (hno : ∀ (z : Fin (2 * k + 1) → ℤ) (L J : Finset (Fin (2 * k + 1))) (s : ℕ),
      Ctx k ((E k : ℤ) - 2) z L J s → False)
    (T : Tournament (2 * k + 1)) : k ^ 2 + E k ≤ 2 * partitionNumber T := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := even_sq_add_E k
  have hE2 : 2 ≤ E k := by
    have : (2 : ℤ) ≤ E k := by linarith
    exact_mod_cast this
  have hP : 2 * partitionNumber T ≤ k ^ 2 + E k - 2 := by omega
  have hc : ((k ^ 2 + E k - 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 + ((E k : ℤ) - 2) := by
    push_cast [show 2 ≤ k ^ 2 + E k by omega]
    ring
  have hh := levels_of_bound T _ _ hc hP
  have hcex : ∀ X : Finset (Fin (2 * k + 1)), X.card = k →
      (k : ℤ) - ((E k : ℤ) - 2) ≤ 2 * |scoreSum T k X| := by
    intro X hX
    have := hh X 0 (by omega)
    unfold Dl at this
    unfold scoreSum
    simpa using this
  have C := cex_of_tournament T _ hcex
  rcases core_blocks hD0 hkD C with hB | hB
  · obtain ⟨L, J, s, h1, h2, h3, h4, h5, h6, h7⟩ := hB
    exact hno _ _ _ _ ⟨C, h1, h2, h3, h4, h5, h6, h7, hh⟩
  · obtain ⟨L, J, s, h1, h2, h3, h4, h5, h6, h7⟩ := hB
    refine hno (fun v => -((outDeg T v : ℤ) - k)) _ _ _
      ⟨C.neg, h1, h2, h3, h4, h5, h6, h7, fun X g hs => ?_⟩
    rw [sum_neg_distrib, abs_neg]
    exact hh X g hs

theorem lower_of_trees (k Dn : ℕ) (hE : E k = Dn + 2) (hk : 2 * Dn < k) (ts : List (List ℕ))
    (htr : Check.allOK k Dn (Check.allPairs Dn) ts = true) (T : Tournament (2 * k + 1)) :
    k ^ 2 + E k ≤ 2 * partitionNumber T := by
  have e : (E k : ℤ) - 2 = (Dn : ℤ) := by rw [hE]; push_cast; ring
  refine lower_of_noctx k (by rw [e]; positivity) (by rw [e]; exact_mod_cast hk) (fun z L J s c => ?_) T
  rw [e] at c
  exact c.no_ctx_tree ts htr

end TournamentPartition
