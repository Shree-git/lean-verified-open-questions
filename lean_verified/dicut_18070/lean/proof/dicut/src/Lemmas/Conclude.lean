import Lemmas.MainArg

/-!
# The conclusion of the main argument

Under `NumHyp k D` with `D + 2 = E(k)`, the context of Lemma B is contradictory.
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem arithB2 (s D k Dh : ℤ) (hs : s ≤ D) (hk : 0 < k - Dh) (hD : 0 ≤ D)
    (h : (D + 1) * k < (k - D) * (k - Dh)) (hk0 : 0 ≤ k) : (s + 1) * k < (k - s) * (k - Dh) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hk.le]

theorem arithC (a k s h D Zn : ℤ) (ha : 0 < a) (hks : 0 < k - s) (hkD : 0 < k - (D + h * h + h))
    (hZ1 : a * (k - D) ≤ Zn) (hZ2 : Zn ≤ a * k) (hs0 : 0 ≤ s) (hk : 0 < k) (hDh : 0 ≤ D + h * h + h)
    (hC : a * (k - s) * (k - (D + h * h + h)) ≤ Zn * (k - s - h * (2 * s + 1))) :
    2 * h * s ≤ D + h * h := by
  have hpos : 0 < a * (k - s) * (k - (D + h * h + h)) := by positivity
  have hkD' : 0 < k - D := by nlinarith
  have hZpos : 0 < Zn := lt_of_lt_of_le (mul_pos ha hkD') hZ1
  have hW : 0 < k - s - h * (2 * s + 1) := by
    by_contra hW; push Not at hW
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hZpos.le hW]
  have h2 : a * ((k - s) * (k - (D + h * h + h))) ≤ a * (k * (k - s - h * (2 * s + 1))) := by
    nlinarith [mul_le_mul_of_nonneg_right hZ2 hW.le]
  have h3 := le_of_mul_le_mul_left h2 ha
  have h4 : k * (h * (2 * s + 1)) ≤ k * (D + h * h + h) := by
    have : 0 ≤ s * (D + h * h + h) := mul_nonneg hs0 hDh
    nlinarith
  have := le_of_mul_le_mul_left h4 hk
  nlinarith

theorem arith_t (s k y Ds : ℤ) (hs : 1 ≤ s) (hkD : 0 < k - Ds)
    (h : k - Ds ≤ 2 * (s * y + (k - 2 * s) * s)) : 0 ≤ k + y - s := by
  by_contra hneg
  push Not at hneg
  nlinarith

namespace Ctx

variable {k : ℕ} {D : ℤ} {z : ι → ℤ} {L J : Finset ι} {s : ℕ}

set_option maxHeartbeats 1000000 in
theorem no_ctx (c : Ctx k D z L J s) (hN : NumHyp k D) (hE : D + 2 = E k) : False := by
  obtain ⟨hD0, hk1, hk4, hbr⟩ := hN
  have hcard := c.card
  have hm := c.mids_card
  -- the low block
  have hlo := c.cex.lo L
  have htwo := two_mul_choose_two L.card
  have hsumk : ∑ v ∈ L, ((k : ℤ) + z v) = (L.card : ℤ) * k + ∑ v ∈ L, z v := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hZup : ∑ v ∈ L, z v ≤ (L.card : ℤ) * (D - k) := by
    have := sum_le_card_nsmul L z (D - k) c.low
    rwa [nsmul_eq_mul] at this
  have haz : (L.card : ℤ) = J.card + 2 * s + 1 := by exact_mod_cast hcard
  have ha0 : (0 : ℤ) < L.card := by rw [haz]; positivity
  have hL0lo : (L.card : ℤ) * (L.card - 1) ≤ 2 * ((L.card : ℤ) * k + ∑ v ∈ L, z v) := by
    rw [← hsumk, ← htwo]; linarith
  have hL0D : (L.card : ℤ) * k + ∑ v ∈ L, z v ≤ (L.card : ℤ) * D := by linarith
  have hab : 2 * (s : ℤ) + J.card ≤ 2 * D := by
    have : (L.card : ℤ) * (L.card - 1) ≤ (L.card : ℤ) * (2 * D) := by linarith
    have := le_of_mul_le_mul_left this ha0
    linarith
  have hsk : s + 2 * J.card ≤ k := by
    have : (s : ℤ) + 2 * J.card ≤ k := by
      have : (0 : ℤ) ≤ s := by positivity
      linarith
    exact_mod_cast this
  have hs2k : 2 * s + 2 * J.card ≤ k := by
    have : 2 * (s : ℤ) + 2 * J.card ≤ k := by
      have : (0 : ℤ) ≤ J.card := by positivity
      linarith
    exact_mod_cast this
  have hsD : (s : ℤ) ≤ D := by
    have : (0 : ℤ) ≤ J.card := by positivity
    linarith
  -- the hypotheses at this index
  have hsec : SecHyp k D s := by
    rcases hbr with ⟨h, h1, hB1, hB4, hB2, hall⟩ | hall
    · apply hall s (by positivity) hsD
      have hh0 : (1 : ℤ) ≤ h := by exact_mod_cast h1
      have hDl : Dl D h = D + (h : ℤ) * h + h := rfl
      have hP := c.layers h (by rw [hDl]; linarith)
        (fun _ => by
          rw [hDl]
          exact arithB2 _ _ _ _ hsD (by linarith) hD0 hB2 (by positivity))
        hsk
      have hkh : s + 2 * J.card + h ≤ k := by
        have : (s : ℤ) + 2 * J.card + h ≤ k := by
          have : (0 : ℤ) ≤ s := by positivity
          linarith
        exact_mod_cast this
      have hC := c.lemmaC h (hP h le_rfl) hkh
      rw [hDl] at hC
      have hZneg : (L.card : ℤ) * (k - D) ≤ -∑ v ∈ L, z v := by linarith
      have hZak : -∑ v ∈ L, z v ≤ (L.card : ℤ) * k := by linarith
      have hks : (0 : ℤ) < k - s := by linarith
      have hkD : (0 : ℤ) < k - (D + (h : ℤ) * h + h) := by linarith
      have hDh : (0 : ℤ) ≤ D + (h : ℤ) * h + h := by positivity
      exact arithC _ _ _ _ _ _ ha0 hks hkD hZneg hZak (by positivity) (by linarith) hDh hC
    · exact hall s (by positivity) hsD
  obtain ⟨S1, S2, S3⟩ := hsec
  have hDls : Dl D s = D + (s : ℤ) * s + s := rfl
  have hPs := c.layers s (by rw [hDls]; linarith) (fun _ => by rw [hDls]; linarith) hsk
  have hP := hPs s le_rfl
  have hk0 : (0 : ℤ) < k := by linarith
  -- Lemma D
  have hLD : 0 < (s : ℤ) → (L.card : ℤ) * (k - s) * (k - (D + s * s + s)) ≤
      ((L.card : ℤ) * k - ((L.card : ℤ) * k + ∑ v ∈ L, z v)) * (k - 2 * s * s - 2 * s) := by
    intro _
    have := c.lemmaC s hP (by omega)
    rw [hDls] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have huv := S3 J.card L.card ((L.card : ℤ) * k + ∑ v ∈ L, z v) (by positivity) haz hab hL0lo
    hL0D hLD
  obtain ⟨hU, hV⟩ := huv
  -- the sets
  obtain ⟨A, hAL, hAc, -, hAx⟩ := exists_min_subset L z s (by omega)
  obtain ⟨A', hA'L, hA'c, -, hA'x⟩ := exists_max_subset L z (s + 1) (by omega)
  obtain ⟨Bp, hBpM, hBpc, hBpmin, hBpx⟩ := exists_min_subset (mids L J) z (k - 2 * s) (by omega)
  obtain ⟨Tk, hTkM, hTkc, hTkmax, hTkx⟩ := exists_max_subset (mids L J) z k (by omega)
  have i1 := c.useP s hP hAL hAc hBpM (by omega)
  have i2 := c.useQ s hP hA'L hA'c hTkM (by omega)
  rw [hDls] at i1 i2
  have a1 := avg_whole_le A L z hAL hAx
  have a2 := avg_whole_ge A' L z hA'L hA'x
  rw [hAc] at a1
  rw [hA'c] at a2
  push_cast at a2
  have F1 := mean_cmp (mids L J) Bp Tk z hBpM hTkM hBpx hTkx
  rw [hBpc, hTkc] at F1
  have hpz : ((k - 2 * s : ℕ) : ℤ) = (k : ℤ) - 2 * s := by omega
  rw [hpz] at F1
  have hss : (s : ℤ) ≤ s * s := by exact_mod_cast Nat.le_mul_self s
  have hp : (0 : ℤ) < (k : ℤ) - 2 * s := by linarith
  have Fi : (L.card : ℤ) * (k - (D + s * s + s)) + 2 * s * ((L.card : ℤ) * k - ((L.card : ℤ) * k + ∑ v ∈ L, z v))
      ≤ 2 * (L.card : ℤ) * ∑ v ∈ Bp, z v := by
    have := mul_le_mul_of_nonneg_left i1 ha0.le
    linarith
  have Fii : 2 * (L.card : ℤ) * ∑ v ∈ Tk, z v ≤ -((L.card : ℤ) * (k - (D + s * s + s)))
      + 2 * (s + 1) * ((L.card : ℤ) * k - ((L.card : ℤ) * k + ∑ v ∈ L, z v)) := by
    have := mul_le_mul_of_nonneg_left i2 ha0.le
    linarith
  have hJz : (0 : ℤ) ≤ J.card := by positivity
  -- U ≤ s
  have hβ : ∑ v ∈ Bp, z v ≤ ((k : ℤ) - 2 * s) * s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hzx⟩ : ∃ x ∈ Bp, (s : ℤ) + 1 ≤ z x := by
      by_contra hno
      push Not at hno
      have := sum_le_card_nsmul Bp z s (fun x hx => by have := hno x hx; omega)
      rw [nsmul_eq_mul, hBpc, hpz] at this
      linarith
    obtain ⟨T2, hT2B, hT2c, -, hT2x⟩ := exists_max_subset Bp z (2 * J.card) (by omega)
    have aT2 := avg_whole_ge T2 Bp z hT2B hT2x
    rw [hT2c, hBpc, hpz] at aT2
    have hdis : Disjoint (mids L J \ Bp) T2 :=
      disjoint_of_subset_right hT2B sdiff_disjoint
    have hKsub : (mids L J \ Bp) ∪ T2 ⊆ mids L J :=
      union_subset sdiff_subset (hT2B.trans hBpM)
    have hKc : ((mids L J \ Bp) ∪ T2).card = k := by
      rw [card_union_of_disjoint hdis, card_sdiff_of_subset hBpM, hBpc, hT2c]
      omega
    have hK := hTkmax _ hKsub hKc
    rw [sum_union hdis] at hK
    have hrest : ((k : ℤ) - 2 * J.card) * (s + 1) ≤ ∑ v ∈ mids L J \ Bp, z v := by
      have := card_nsmul_le_sum (mids L J \ Bp) z ((s : ℤ) + 1) (fun y hy => by
        rw [mem_sdiff] at hy
        exact hzx.trans (hBpx x hx y hy.1 hy.2))
      rw [nsmul_eq_mul, card_sdiff_of_subset hBpM, hBpc] at this
      have e : ((mids L J).card - (k - 2 * s) : ℕ) = k - 2 * J.card := by omega
      rw [e] at this
      have e2 : ((k - 2 * J.card : ℕ) : ℤ) = (k : ℤ) - 2 * J.card := by omega
      rw [e2] at this
      linarith
    have F0 : ((k : ℤ) - 2 * s) * (k - 2 * J.card) * (s + 1) + 2 * J.card * ∑ v ∈ Bp, z v
        ≤ ((k : ℤ) - 2 * s) * ∑ v ∈ Tk, z v := by
      push_cast at aT2
      have := mul_le_mul_of_nonneg_left hrest hp.le
      have := mul_le_mul_of_nonneg_left hK hp.le
      linarith
    exact arithU k s J.card L.card ((L.card : ℤ) * k + ∑ v ∈ L, z v) (D + s * s + s) _ _ hk0 ha0
      hp (by linarith) F0 F1 Fi Fii hU
  rcases Nat.eq_zero_or_pos s with hs0 | hs1
  · subst hs0
    push_cast at Fi hβ
    have h1 : 0 < (L.card : ℤ) * (k - (D + 0 * 0 + 0)) := mul_pos ha0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hβ ha0.le
    linarith
  have hs1z : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  -- V ≥ s
  have hτ : (k : ℤ) * s ≤ ∑ v ∈ Tk, z v := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hzx⟩ : ∃ x ∈ Tk, z x ≤ (s : ℤ) - 1 := by
      by_contra hno
      push Not at hno
      have := card_nsmul_le_sum Tk z s (fun x hx => by have := hno x hx; omega)
      rw [nsmul_eq_mul, hTkc] at this
      linarith
    obtain ⟨B2, hB2T, hB2c, -, hB2x⟩ := exists_min_subset Tk z (2 * J.card) (by omega)
    have aB2 := avg_whole_le B2 Tk z hB2T hB2x
    rw [hB2c, hTkc] at aB2
    have hdis : Disjoint (mids L J \ Tk) B2 :=
      disjoint_of_subset_right hB2T sdiff_disjoint
    have hKsub : (mids L J \ Tk) ∪ B2 ⊆ mids L J :=
      union_subset sdiff_subset (hB2T.trans hTkM)
    have hKc : ((mids L J \ Tk) ∪ B2).card = Bp.card := by
      rw [card_union_of_disjoint hdis, card_sdiff_of_subset hTkM, hTkc, hB2c, hBpc]
      omega
    have hK := hBpmin _ hKsub (by rw [hKc, hBpc])
    rw [sum_union hdis] at hK
    have hrest : ∑ v ∈ mids L J \ Tk, z v ≤ ((k : ℤ) - 2 * s - 2 * J.card) * (s - 1) := by
      have := sum_le_card_nsmul (mids L J \ Tk) z ((s : ℤ) - 1) (fun y hy => by
        rw [mem_sdiff] at hy
        exact (hTkx x hx y hy.1 hy.2).trans hzx)
      rw [nsmul_eq_mul, card_sdiff_of_subset hTkM, hTkc] at this
      have e : ((mids L J).card - k : ℕ) = k - 2 * s - 2 * J.card := by omega
      rw [e] at this
      have e2 : ((k - 2 * s - 2 * J.card : ℕ) : ℤ) = (k : ℤ) - 2 * s - 2 * J.card := by omega
      rw [e2] at this
      linarith
    have G0 : (k : ℤ) * ∑ v ∈ Bp, z v ≤ k * (k - 2 * s - 2 * J.card) * (s - 1) + 2 * J.card * ∑ v ∈ Tk, z v := by
      push_cast at aB2
      have := mul_le_mul_of_nonneg_left hrest hk0.le
      have := mul_le_mul_of_nonneg_left hK hk0.le
      linarith
    have hV' := hV.resolve_left (by omega)
    exact arithV k s J.card L.card ((L.card : ℤ) * k + ∑ v ∈ L, z v) (D + s * s + s) _ _ hk0 ha0
      hp (by linarith) G0 F1 Fi Fii hV'
  -- the low of rank s + 1
  have hLA : (L \ A).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hAL, hAc]; omega
  obtain ⟨y, hy, hymin⟩ := exists_min_image (L \ A) z hLA
  rw [mem_sdiff] at hy
  obtain ⟨A'', hA''sub, hA''c⟩ := exists_subset_card_eq (s := L \ A) (n := s + 1)
    (by rw [card_sdiff_of_subset hAL, hAc]; omega)
  have hA''L : A'' ⊆ L := hA''sub.trans sdiff_subset
  have i4 := c.useQ s hP hA''L hA''c hTkM (by omega)
  rw [hDls] at i4
  have hAy : ∑ v ∈ A, z v ≤ s * z y := by
    have := sum_le_card_nsmul A z (z y) (fun x hx => hAx x hx y hy.1 hy.2)
    rwa [nsmul_eq_mul, hAc] at this
  have hA''y : ((s : ℤ) + 1) * z y ≤ ∑ v ∈ A'', z v := by
    have := card_nsmul_le_sum A'' z (z y) (fun w hw => hymin w (hA''sub hw))
    rw [nsmul_eq_mul, hA''c] at this
    push_cast at this
    linarith
  -- t = j - s with j = k + z y
  have ht : 0 ≤ (k : ℤ) + z y - s :=
    arith_t s k (z y) (D + s * s + s) hs1z (by linarith) (by linarith)
  have hcost := E_le_cost k s ((k : ℤ) + z y - s).toNat
  unfold cost at hcost
  have hc2 : ((s ^ 2 + ((k : ℤ) + z y - s).toNat +
      Int.natAbs ((k : ℤ) - 2 * s * (((k : ℤ) + z y - s).toNat : ℕ) - s
        - (((k : ℤ) + z y - s).toNat : ℕ)) : ℕ) : ℤ)
      = (s : ℤ) ^ 2 + ((k : ℤ) + z y - s)
        + |(k : ℤ) - 2 * s * ((k : ℤ) + z y - s) - s - ((k : ℤ) + z y - s)| := by
    push_cast [Int.toNat_of_nonneg ht]
    try rfl
  have hcz := Nat.cast_le (α := ℤ) |>.mpr hcost
  rw [hc2] at hcz
  have hab1 : |(k : ℤ) - 2 * s * ((k : ℤ) + z y - s) - s - ((k : ℤ) + z y - s)|
      ≤ D - (s : ℤ) ^ 2 - ((k : ℤ) + z y - s) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

end Ctx

end TournamentPartition
