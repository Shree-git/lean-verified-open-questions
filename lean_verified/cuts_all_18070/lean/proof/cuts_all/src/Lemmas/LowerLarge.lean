import Lemmas.Core
import Lemmas.Arith
import Lemmas.OrderStat

/-!
# Order-statistic argument (note, lines 132–174) from the block structure (3)

`order_stat` is stated for an arbitrary centred integer function `z` on the `2k+1` vertices; it
is applied below to `z = d⁺ − k` and, after arc reversal, to `z = k − d⁺`.
-/

namespace TournamentBisection

open Finset

set_option maxHeartbeats 2000000 in
theorem order_stat {k : ℕ} (z : Fin (2 * k + 1) → ℤ) (D : ℤ)
    (hsum : ∑ v, z v = 0) (hk4 : 4 * D < k) (hD0 : 0 ≤ D)
    (hfact : (D + 1) ^ 2 ≤ 5 * k - 2 * D)
    (L J : Finset (Fin (2 * k + 1))) (s : ℕ) (hLJ : Disjoint L J)
    (ha : L.card = J.card + 2 * s + 1)
    (hlow : ∀ v ∈ L, z v + k ≤ D)
    (hint : (L.card : ℤ) * (L.card - 1) ≤ 2 * ∑ v ∈ L, (z v + k))
    (hsign : ∀ X : Finset (Fin (2 * k + 1)), X.card = k → (X ∩ L).card = s + (X ∩ J).card →
      (k : ℤ) - D ≤ 2 * ∑ v ∈ X, z v) :
    ∃ s t : ℕ, (s : ℤ) + t + |(k : ℤ) - s - t - 2 * s * t| ≤ D := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = (L ∪ J)ᶜ := ⟨_, rfl⟩
  have hLM : ∀ v ∈ M, v ∉ L := fun v hv hvL => by
    rw [hMdef, mem_compl, mem_union] at hv; exact hv (Or.inl hvL)
  have hJM : ∀ v ∈ M, v ∉ J := fun v hv hvJ => by
    rw [hMdef, mem_compl, mem_union] at hv; exact hv (Or.inr hvJ)
  have hLJ' : ∀ v ∈ L, v ∉ J := fun v hv hvJ => Finset.disjoint_left.mp hLJ hv hvJ
  have hcardM : M.card + L.card + J.card = 2 * k + 1 := by
    have h1 := card_compl (L ∪ J)
    rw [← hMdef, card_union_of_disjoint hLJ, Fintype.card_fin] at h1
    have h2 : L.card + J.card ≤ 2 * k + 1 := by
      rw [← card_union_of_disjoint hLJ]; simpa using card_le_univ (L ∪ J)
    omega
  have hsk : s ≤ k := by omega
  obtain ⟨p, hp⟩ : ∃ p, p + s = k := ⟨k - s, by omega⟩
  have hpz : (p : ℤ) + s = k := by exact_mod_cast hp
  have haz : (L.card : ℤ) = J.card + 2 * s + 1 := by exact_mod_cast ha
  have hmz : (M.card : ℤ) + 2 * J.card = 2 * p := by
    have : M.card + 2 * J.card = 2 * p := by omega
    exact_mod_cast this
  -- abbreviations
  generalize hA : (L.card : ℤ) = A at haz hint
  generalize hB : (J.card : ℤ) = B at haz hmz
  have hA1 : 1 ≤ A := by rw [← hA]; exact_mod_cast (show 1 ≤ L.card by omega)
  have hB0 : 0 ≤ B := by rw [← hB]; exact Int.natCast_nonneg _
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg _
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg _
  generalize hΛdef : ∑ v ∈ L, (z v + k) = Λ at hint
  generalize hZdef : ∑ v ∈ L, z v = ZL
  have hΛ : Λ = ZL + A * k := by
    rw [← hΛdef, ← hZdef, ← hA, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hΛup : Λ ≤ A * D := by
    have := Finset.sum_le_card_nsmul L (fun v => z v + k) D hlow
    rw [nsmul_eq_mul, hA, hΛdef] at this; exact this
  -- K·y bound
  have hKY : 4 * (A * D - Λ) + A ≤ A * (p - 2 * B) := by
    linarith [mul_nonneg (by linarith : (0 : ℤ) ≤ A)
      (by linarith : (0 : ℤ) ≤ k - 4 * D - 1 + 3 * s), congrArg (· * A) hpz,
      congrArg (· * A) haz]
  have hy1 : 1 ≤ (p : ℤ) - 2 * B := by
    by_contra h
    push Not at h
    linarith [mul_nonneg (by linarith : (0 : ℤ) ≤ A) (by linarith : (0 : ℤ) ≤ -((p : ℤ) - 2 * B))]
  have hy1n : 2 * J.card + 1 ≤ p := by
    have : (2 * J.card + 1 : ℤ) ≤ p := by rw [hB]; linarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ : ∃ y, y + 2 * J.card = p := ⟨p - 2 * J.card, by omega⟩
  have hyz : (y : ℤ) = p - 2 * B := by
    rw [← hB]; have : (y : ℤ) + 2 * J.card = p := by exact_mod_cast hy
    linarith
  have hMc : M.card = p + y := by omega
  have hΛs : A * s ≤ Λ := by
    linarith [mul_nonneg (by linarith : (0 : ℤ) ≤ A) hB0, congrArg (· * A) haz]
  -- sign lemmas for the two index classes
  have sign_low : ∀ F' ⊆ L, F'.card = s → ∀ P ⊆ M, P.card = p →
      (k : ℤ) - D ≤ 2 * (∑ v ∈ F', z v + ∑ v ∈ P, z v) := by
    intro F' hF' hF'c P hP hPc
    have hdisj : Disjoint F' P :=
      Finset.disjoint_left.mpr fun v hv hvP => hLM v (hP hvP) (hF' hv)
    have e1 : (F' ∪ P) ∩ L = F' := by
      ext v; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hL⟩
        · exact h
        · exact absurd hL (hLM v (hP h))
      · intro h; exact ⟨Or.inl h, hF' h⟩
    have e2 : (F' ∪ P) ∩ J = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      rw [mem_inter, mem_union] at hv
      rcases hv with ⟨h | h, hJ⟩
      · exact hLJ' v (hF' h) hJ
      · exact hJM v (hP h) hJ
    have h1 := hsign (F' ∪ P) (by rw [card_union_of_disjoint hdisj]; omega)
      (by rw [e1, e2, hF'c]; simp)
    rwa [sum_union hdisj] at h1
  have sign_high : ∀ G' ⊆ L, G'.card = s + 1 → ∀ P ⊆ M, P.card = p →
      (k : ℤ) - D ≤ -2 * (∑ v ∈ G', z v + ∑ v ∈ P, z v) := by
    intro G' hG' hG'c P hP hPc
    have hdisj : Disjoint G' P :=
      Finset.disjoint_left.mpr fun v hv hvP => hLM v (hP hvP) (hG' hv)
    have e1 : (G' ∪ P)ᶜ ∩ L = L \ G' := by
      ext v; simp only [mem_inter, mem_union, mem_compl, mem_sdiff]
      constructor
      · rintro ⟨h, hL⟩; exact ⟨hL, fun h' => h (Or.inl h')⟩
      · rintro ⟨hL, hG⟩
        exact ⟨fun h => h.elim hG (fun h' => hLM v (hP h') hL), hL⟩
    have e2 : (G' ∪ P)ᶜ ∩ J = J := by
      ext v; simp only [mem_inter, mem_union, mem_compl]
      constructor
      · rintro ⟨_, hJ⟩; exact hJ
      · intro hJ
        exact ⟨fun h => h.elim (fun h' => hLJ' v (hG' h') hJ) (fun h' => hJM v (hP h') hJ), hJ⟩
    have hc1 := card_compl (G' ∪ P)
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hc1
    have hc2 := card_sdiff_add_card_eq_card hG'
    have h1 := hsign (G' ∪ P)ᶜ (by omega) (by rw [e1, e2]; omega)
    have h2 := sum_compl_add_sum (G' ∪ P) z
    rw [hsum, sum_union hdisj] at h2
    linarith
  -- extremal sets
  obtain ⟨F, hFL, hFc, -, hFex⟩ := exists_min_subset L z s (by omega)
  obtain ⟨G, hGL, hGc, -, hGex⟩ := exists_max_subset L z (s + 1) (by omega)
  obtain ⟨Pb, hPbM, hPbc, hPbmin, hPbex⟩ := exists_min_subset M z p (by omega)
  obtain ⟨Pt, hPtM, hPtc, hPtmax, hPtex⟩ := exists_max_subset M z p (by omega)
  generalize hSU : ∑ v ∈ Pb, z v = SU at hPbmin
  generalize hSV : ∑ v ∈ Pt, z v = SV at hPtmax
  have hF2 : A * ∑ v ∈ F, z v ≤ s * ZL := by
    have h1 := avg_le F L z hFL hFex
    have h2 := card_sdiff_add_card_eq_card hFL
    have h3 := sum_sdiff hFL (f := z)
    have h4 : ((L \ F).card : ℤ) = A - s := by
      rw [← hA, ← hFc]; have : ((L \ F).card : ℤ) + F.card = L.card := by exact_mod_cast h2
      linarith
    rw [h4, hFc] at h1
    rw [hZdef] at h3
    have h5 : ∑ v ∈ L \ F, z v = ZL - ∑ v ∈ F, z v := by linarith
    rw [h5] at h1
    linarith
  have hG2 : ((s : ℤ) + 1) * ZL ≤ A * ∑ v ∈ G, z v := by
    have h1 := avg_ge G L z hGL hGex
    have h2 := card_sdiff_add_card_eq_card hGL
    have h3 := sum_sdiff hGL (f := z)
    have h4 : ((L \ G).card : ℤ) = A - s - 1 := by
      rw [← hA]; have : ((L \ G).card : ℤ) + G.card = L.card := by exact_mod_cast h2
      rw [hGc] at this; push_cast at this; linarith
    rw [h4, hGc] at h1
    rw [hZdef] at h3
    have h5 : ∑ v ∈ L \ G, z v = ZL - ∑ v ∈ G, z v := by linarith
    rw [h5] at h1
    push_cast at h1
    linarith
  have hI := sign_low F hFL hFc Pb hPbM hPbc
  have hII := sign_high G hGL hGc Pt hPtM hPtc
  rw [hSU] at hI
  rw [hSV] at hII
  have hIa : A * ((k : ℤ) - D) ≤ 2 * (s * ZL) + 2 * (A * SU) := by
    linarith [mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℤ) ≤ A)]
  have hIIa : A * ((k : ℤ) - D) ≤ -2 * ((s + 1) * ZL) - 2 * (A * SV) := by
    linarith [mul_le_mul_of_nonneg_left hII (by linarith : (0 : ℤ) ≤ A)]
  have hUV : SU ≤ SV := hSU ▸ hPtmax Pb hPbM hPbc
  have h5 : A * (SV - SU) ≤ A * D - Λ := by linarith
  have hU : 4 * (p : ℤ) * s - 3 * p ≤ 4 * SU := by
    have hP : 0 ≤ A * (4 * SU - 4 * p * s + 3 * p) := by
      linarith [mul_nonneg (by linarith : (0 : ℤ) ≤ A) (by linarith : (0 : ℤ) ≤ 5 * k - 2 * D - (D + 1) ^ 2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ A) (sq_nonneg (D + 1 - 2 * s)),
        mul_nonneg hs0 (by linarith : (0 : ℤ) ≤ A * D - Λ),
        mul_nonneg (by linarith : (0 : ℤ) ≤ A) hs0,
        congrArg (· * (A * s)) hpz, congrArg (· * A) hpz, congrArg (· * (s : ℤ)) hΛ]
    by_contra h
    push Not at h
    linarith [mul_pos (by linarith : (0 : ℤ) < A) (by linarith : (0 : ℤ) < -(4 * SU - 4 * p * s + 3 * p))]
  have hV : 4 * SV ≤ 4 * (p : ℤ) * s + 3 * p := by
    have hP : 0 ≤ A * (4 * p * s + 3 * p - 4 * SV) := by
      linarith [mul_nonneg (by linarith : (0 : ℤ) ≤ s + 1) (by linarith : (0 : ℤ) ≤ Λ - A * s),
        mul_nonneg (by linarith : (0 : ℤ) ≤ A) (by linarith : (0 : ℤ) ≤ k + s - 2 * D),
        congrArg (· * (A * s)) hpz, congrArg (· * A) hpz, congrArg (· * ((s : ℤ) + 1)) hΛ]
    by_contra h
    push Not at h
    linarith [mul_pos (by linarith : (0 : ℤ) < A) (by linarith : (0 : ℤ) < -(4 * p * s + 3 * p - 4 * SV))]
  have hpPos : (0 : ℤ) < p := by linarith
  -- the gap between the extreme p-sums is at least y/4, contradicting (5) and K·y
  have finish : 4 * (SV - SU) ≥ (y : ℤ) → False := by
    intro h
    linarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℤ) ≤ A), congrArg (A * ·) hyz]
  have hyp : y ≤ p := by omega
  have hMPb := card_sdiff_add_card_eq_card hPbM
  have hMPt := card_sdiff_add_card_eq_card hPtM
  rcases lt_or_ge ((p : ℤ) * s) SU with hlt | hle1
  · exfalso
    obtain ⟨x, hxPb, hx⟩ : ∃ x ∈ Pb, (s : ℤ) + 1 ≤ z x := by
      by_contra hno
      push Not at hno
      have := Finset.sum_le_card_nsmul Pb z s (fun x hx => by linarith [hno x hx])
      rw [nsmul_eq_mul, hPbc, hSU] at this
      linarith
    have hout : ∀ w ∈ M \ Pb, (s : ℤ) + 1 ≤ z w := fun w hw =>
      le_trans hx (hPbex x hxPb w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2)
    obtain ⟨R, hRP, hRc, -, hRex⟩ := exists_max_subset Pb z (p - y) (by omega)
    have havg := avg_ge R Pb z hRP hRex
    have hPR := card_sdiff_add_card_eq_card hRP
    have hsR := sum_sdiff hRP (f := z)
    rw [hSU] at hsR
    have hc1 : ((Pb \ R).card : ℤ) = y := by
      have : (Pb \ R).card = y := by omega
      exact_mod_cast this
    have hc2 : (R.card : ℤ) = p - y := by
      rw [hRc]; push_cast [hyp]; ring
    rw [hc1, hc2] at havg
    have hdisj : Disjoint (M \ Pb) R :=
      Finset.disjoint_left.mpr fun v hv hvR => (mem_sdiff.1 hv).2 (hRP hvR)
    have hQM : (M \ Pb) ∪ R ⊆ M := union_subset sdiff_subset (hRP.trans hPbM)
    have hQc : ((M \ Pb) ∪ R).card = p := by rw [card_union_of_disjoint hdisj]; omega
    have hQ := hPtmax _ hQM hQc
    rw [sum_union hdisj] at hQ
    have hlowQ := Finset.card_nsmul_le_sum (M \ Pb) z ((s : ℤ) + 1) hout
    rw [nsmul_eq_mul] at hlowQ
    have hc3 : ((M \ Pb).card : ℤ) = y := by
      have : (M \ Pb).card = y := by omega
      exact_mod_cast this
    rw [hc3] at hlowQ
    apply finish
    have hy0 : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have k1 : (p : ℤ) * SV ≥ p * (y * (s + 1)) + p * ∑ v ∈ R, z v :=
      by linarith [mul_le_mul_of_nonneg_left (show (y : ℤ) * (s + 1) + ∑ v ∈ R, z v ≤ SV by linarith) hp0]
    have k2 : (p : ℤ) * (SV - SU) ≥ y * (p * (s + 1) - SU) := by
      linarith [congrArg (((p : ℤ) - y) * ·) hsR]
    have k3 : 0 ≤ (y : ℤ) * (4 * (p * (s + 1) - SU) - p) :=
      mul_nonneg hy0 (by linarith)
    by_contra hc
    push Not at hc
    linarith [mul_pos hpPos (by linarith : (0 : ℤ) < y - 4 * (SV - SU))]
  rcases lt_or_ge SV ((p : ℤ) * s) with hlt | hle2
  · exfalso
    obtain ⟨x, hxPt, hx⟩ : ∃ x ∈ Pt, z x ≤ (s : ℤ) - 1 := by
      by_contra hno
      push Not at hno
      have := Finset.card_nsmul_le_sum Pt z s (fun x hx => by linarith [hno x hx])
      rw [nsmul_eq_mul, hPtc, hSV] at this
      linarith
    have hout : ∀ w ∈ M \ Pt, z w ≤ (s : ℤ) - 1 := fun w hw =>
      le_trans (hPtex x hxPt w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2) hx
    obtain ⟨R, hRP, hRc, -, hRex⟩ := exists_min_subset Pt z (p - y) (by omega)
    have havg := avg_le R Pt z hRP hRex
    have hPR := card_sdiff_add_card_eq_card hRP
    have hsR := sum_sdiff hRP (f := z)
    rw [hSV] at hsR
    have hc1 : ((Pt \ R).card : ℤ) = y := by
      have : (Pt \ R).card = y := by omega
      exact_mod_cast this
    have hc2 : (R.card : ℤ) = p - y := by
      rw [hRc]; push_cast [hyp]; ring
    rw [hc1, hc2] at havg
    have hdisj : Disjoint (M \ Pt) R :=
      Finset.disjoint_left.mpr fun v hv hvR => (mem_sdiff.1 hv).2 (hRP hvR)
    have hQM : (M \ Pt) ∪ R ⊆ M := union_subset sdiff_subset (hRP.trans hPtM)
    have hQc : ((M \ Pt) ∪ R).card = p := by rw [card_union_of_disjoint hdisj]; omega
    have hQ := hPbmin _ hQM hQc
    rw [sum_union hdisj] at hQ
    have hhiQ := Finset.sum_le_card_nsmul (M \ Pt) z ((s : ℤ) - 1) hout
    rw [nsmul_eq_mul] at hhiQ
    have hc3 : ((M \ Pt).card : ℤ) = y := by
      have : (M \ Pt).card = y := by omega
      exact_mod_cast this
    rw [hc3] at hhiQ
    apply finish
    have hy0 : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have k1 : (p : ℤ) * SU ≤ p * (y * (s - 1)) + p * ∑ v ∈ R, z v :=
      by linarith [mul_le_mul_of_nonneg_left (show SU ≤ (y : ℤ) * (s - 1) + ∑ v ∈ R, z v by linarith) hp0]
    have k2 : (p : ℤ) * (SV - SU) ≥ y * (SV - p * (s - 1)) := by
      linarith [congrArg (((p : ℤ) - y) * ·) hsR]
    have k3 : 0 ≤ (y : ℤ) * (4 * (SV - p * (s - 1)) - p) :=
      mul_nonneg hy0 (by linarith)
    by_contra hc
    push Not at hc
    linarith [mul_pos hpPos (by linarith : (0 : ℤ) < y - 4 * (SV - SU))]
  -- now SU ≤ p s ≤ SV: read off the pair (2s+1, 2t+1)
  have hLFc := card_sdiff_add_card_eq_card hFL
  have hne : (L \ F).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hwLF, hwmin⟩ := Finset.exists_min_image (L \ F) z hne
  have hFj : ∀ x ∈ F, z x ≤ z w := fun x hx =>
    hFex x hx w (mem_sdiff.1 hwLF).1 (mem_sdiff.1 hwLF).2
  obtain ⟨G', hG'sub, hG'c⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ (L \ F).card by omega)
  have hsF := Finset.sum_le_card_nsmul F z (z w) hFj
  rw [nsmul_eq_mul, hFc] at hsF
  have hsG := Finset.card_nsmul_le_sum G' z (z w) (fun x hx => hwmin x (hG'sub hx))
  rw [nsmul_eq_mul, hG'c] at hsG
  push_cast at hsG
  have hjD := hlow w (mem_sdiff.1 hwLF).1
  have e1 := sign_low F hFL hFc Pb hPbM hPbc
  have e2 := sign_high G' (hG'sub.trans sdiff_subset) hG'c Pt hPtM hPtc
  rw [hSU] at e1
  rw [hSV] at e2
  have hkD : (1 : ℤ) ≤ k - D := by linarith
  have ht0 : 0 ≤ z w + p := by
    by_contra h
    push Not at h
    linarith [mul_nonneg hs0 (by linarith : (0 : ℤ) ≤ -(z w + p))]
  refine ⟨s, (z w + p).toNat, ?_⟩
  rw [Int.toNat_of_nonneg ht0]
  have hab : |(k : ℤ) - s - (z w + p) - 2 * s * (z w + p)| ≤ D - s - (z w + p) := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  linarith

open scoped Classical in
theorem outDeg_le_pred {n : ℕ} (T : Tournament n) (v : Fin n) : outDeg T v ≤ n - 1 := by
  unfold outDeg
  calc _ ≤ (univ.erase v).card := card_le_card (fun u hu => by
          rw [mem_erase]
          refine ⟨?_, mem_univ _⟩
          rintro rfl
          exact T.irrefl _ (mem_filter.1 hu).2)
    _ = n - 1 := by simp

theorem sum_outDeg_int (k : ℕ) (T : Tournament (2 * k + 1)) :
    ∑ v, (outDeg T v : ℤ) = k * (2 * k + 1) := by
  have := congrArg (Nat.cast : ℕ → ℤ) ((sum_outDeg_univ T).trans (choose_two_odd k))
  push_cast at this
  exact this

/-- `T_lower_large`, from the interface hypothesis `core3_interface`. -/
theorem lower_large_main (k : ℕ) (hk : 1 ≤ k)
    (hD : 4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ)) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  by_contra hcon
  -- every `k`-set has `2 |S(X)| ≥ k − D` (counterexample hypothesis plus parity of `C`)
  have hcex : ∀ X : Finset (Fin (2 * k + 1)), X.card = k →
      (k : ℤ) - ((C (2 * k + 1) : ℤ) - 3) ≤ 2 * |scoreSum T k X| := by
    intro X hX
    have h1 : (k : ℤ) + 1 < 2 * |scoreSum T k X| + C (2 * k + 1) := by
      by_contra h
      push Not at h
      exact hcon (lower_of_exists T _ ⟨X, hX, h⟩)
    have hpar := C_parity k
    generalize |scoreSum T k X| = S at h1 ⊢
    generalize C (2 * k + 1) = c at h1 hpar ⊢
    omega
  have hsumd := sum_outDeg_int k T
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: every outdegree avoids `1`, so all are even, but they sum to `3`
    obtain rfl : k = 1 := by omega
    have hev : ∀ v, Even (outDeg T v) := by
      intro v
      have h := hcex {v} (card_singleton v)
      simp only [scoreSum, sum_singleton] at h
      have hle := outDeg_le_pred T v
      generalize outDeg T v = d at h hle ⊢
      generalize C (2 * 1 + 1) = c at h hD
      rw [Nat.even_iff]
      rcases abs_cases ((d : ℤ) - (1 : ℕ)) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] at h <;> push_cast at h <;> omega
    have h3 : Even (∑ v, outDeg T v) := Finset.even_sum _ (fun v _ => hev v)
    have h4 : ∑ v, outDeg T v = 3 := by rw [sum_outDeg_univ T]; rfl
    rw [h4] at h3
    exact absurd h3 (by decide)
  · have hC3 := C_ge_three k hk2
    have hsq := C_sq_bound k
    generalize hDdef : (C (2 * k + 1) : ℤ) - 3 = D at hD hcex
    have hC3' : (3 : ℤ) ≤ C (2 * k + 1) := by exact_mod_cast hC3
    have hD0 : 0 ≤ D := by linarith
    have hkD : 2 * D < k := by linarith
    have hfact : (D + 1) ^ 2 ≤ 5 * k - 2 * D := by
      rw [← hDdef]; nlinarith
    have hfin : ∃ s t : ℕ, (s : ℤ) + t + |(k : ℤ) - s - t - 2 * s * t| ≤ D := by
      rcases core3_interface T D hD0 hkD hcex with
        ⟨L, J, s, hLJ, ha, hlow, hsign⟩ | ⟨L, J, s, hLJ, ha, hlow, hsign⟩
      · have hsum : ∑ v, ((outDeg T v : ℤ) - k) = 0 := by
          rw [sum_sub_distrib, hsumd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have hint : (L.card : ℤ) * (L.card - 1) ≤ 2 * ∑ v ∈ L, (((outDeg T v : ℤ) - k) + k) := by
          simp only [sub_add_cancel]
          have h1 := out_low T L
          have h2 := two_mul_choose_two L.card
          linarith
        exact order_stat (fun v => (outDeg T v : ℤ) - k) D hsum hD hD0 hfact L J s hLJ ha
          hlow hint hsign
      · have hsum : ∑ v, ((k : ℤ) - outDeg T v) = 0 := by
          rw [sum_sub_distrib, hsumd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have hint : (L.card : ℤ) * (L.card - 1) ≤ 2 * ∑ v ∈ L, (((k : ℤ) - outDeg T v) + k) := by
          have h1 := out_high T L
          have h2 := two_mul_choose_two L.card
          have h3 : ∑ v ∈ L, (((k : ℤ) - outDeg T v) + k)
              = ∑ v ∈ L, (((2 * k + 1 : ℕ) : ℤ) - 1 - outDeg T v) := by
            apply sum_congr rfl; intro v _; push_cast; ring
          linarith
        exact order_stat (fun v => (k : ℤ) - outDeg T v) D hsum hD hD0 hfact L J s hLJ ha
          hlow hint hsign
    obtain ⟨s, t, h⟩ := hfin
    rw [← hDdef] at h
    exact pair_contra k s t h

end TournamentBisection
