import Lemmas.MainArg
import Lemmas.EArith
import Lemmas.CheckDefs
import Lemmas.Large

/-!
# Soundness of the numeric checker

`checkK k = true → NumHyp k (E k - 2)`.  (AI checks only.)
-/

namespace TournamentPartition

open Check

theorem EcbC_eq (k B : ℕ) : EcbC k B = Ecb k B := rfl

theorem pos_affine (α β x0 x1 x : ℚ) (h0 : 0 < α + β * x0) (h1 : 0 < α + β * x1)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) : 0 < α + β * x := by
  rcases le_total 0 β with hb | hb
  · have := mul_le_mul_of_nonneg_left hx0 hb; linarith
  · have := mul_le_mul_of_nonpos_left hx1 hb; linarith

theorem pos_affine_fn (f : ℚ → ℚ) (hf : ∀ x, f x = f 0 + (f 1 - f 0) * x) (x0 x1 x : ℚ)
    (h0 : 0 < f x0) (h1 : 0 < f x1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) : 0 < f x := by
  rw [hf x]; rw [hf x0] at h0; rw [hf x1] at h1
  exact pos_affine _ _ x0 x1 x h0 h1 hx0 hx1

theorem bilin (f : ℚ → ℚ → ℚ) (hb : ∀ b l, f b l = f 0 l + (f 1 l - f 0 l) * b)
    (hl : ∀ b l, f b l = f b 0 + (f b 1 - f b 0) * l) (B s lm b l : ℚ)
    (h00 : 0 < f 0 s) (h01 : 0 < f 0 lm) (h10 : 0 < f B s) (h11 : 0 < f B lm)
    (hb0 : 0 ≤ b) (hbB : b ≤ B) (hs : s ≤ l) (hlm : l ≤ lm) : 0 < f b l := by
  have e1 : 0 < f b s := pos_affine_fn (fun x => f x s) (fun x => hb x s) 0 B b h00 h10 hb0 hbB
  have e2 : 0 < f b lm := pos_affine_fn (fun x => f x lm) (fun x => hb x lm) 0 B b h01 h11 hb0 hbB
  exact pos_affine_fn (f b) (hl b) s lm l e1 e2 hs hlm

/-- (U) at `l`, as a function over `ℚ`. -/
def fU (k D s b l : ℚ) : ℚ :=
  2 * k * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * l + (k - (D + s * s + s)))
    - (2 * k * (D + s * s + s) - 2 * k * l)

/-- (V) at `l`, as a function over `ℚ`. -/
def fV (k D s b l : ℚ) : ℚ :=
  (k - 2 * b) * ((k - (D + s * s + s)) + 2 * s * (k - l)) - 2 * (k - 2 * s) * (k - 2 * s - 2 * b) * (s - 1)
    - 2 * (k - 2 * s) * ((D + s * s + s) - l)

theorem uv_iff (k D s b ln ld : ℤ) (hld : 0 < ld) :
    UVProp k D s b ln ld ↔
      (0 < fU k D s b ((ln : ℚ) / ld) ∧ (s = 0 ∨ 0 < fV k D s b ((ln : ℚ) / ld))) := by
  have hq : (0 : ℚ) < ld := by exact_mod_cast hld
  have hl : (ln : ℚ) = ld * ((ln : ℚ) / ld) := by field_simp
  generalize (ln : ℚ) / ld = l at hl
  have eU : (((2 * k * ld * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * ln
      + (k - (D + s * s + s)) * ld)) - (2 * k * (D + s * s + s) * ld - 2 * k * ln) : ℤ) : ℚ)
      = ld * fU k D s b l := by
    push_cast; rw [hl]; unfold fU; ring
  have eV : (((k - 2 * b) * ((k - (D + s * s + s)) * ld + 2 * s * (k * ld - ln))
      - 2 * (k - 2 * s) * ld * (k - 2 * s - 2 * b) * (s - 1)
      - 2 * (k - 2 * s) * ((D + s * s + s) * ld - ln) : ℤ) : ℚ) = ld * fV k D s b l := by
    push_cast; rw [hl]; unfold fV; ring
  have hU : (0 : ℤ) < (2 * k * ld * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * ln
      + (k - (D + s * s + s)) * ld)) - (2 * k * (D + s * s + s) * ld - 2 * k * ln) ↔
      0 < fU k D s b l := by
    rw [← Int.cast_pos (R := ℚ), eU]; exact mul_pos_iff_of_pos_left hq
  have hV : (0 : ℤ) < (k - 2 * b) * ((k - (D + s * s + s)) * ld + 2 * s * (k * ld - ln))
      - 2 * (k - 2 * s) * ld * (k - 2 * s - 2 * b) * (s - 1)
      - 2 * (k - 2 * s) * ((D + s * s + s) * ld - ln) ↔ 0 < fV k D s b l := by
    rw [← Int.cast_pos (R := ℚ), eV]; exact mul_pos_iff_of_pos_left hq
  unfold UVProp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hU.1 (by linarith), h2.imp id fun h => hV.1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [hU.2 h1], h2.imp id fun h => by linarith [hV.2 h]⟩

theorem uvB_iff (k D s b ln ld : ℤ) : uvB k D s b ln ld = true ↔ UVProp k D s b ln ld := by
  unfold uvB UVProp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem fU_b (k D s : ℚ) : ∀ b l, fU k D s b l = fU k D s 0 l + (fU k D s 1 l - fU k D s 0 l) * b := by
  intro b l; unfold fU; ring
theorem fU_l (k D s : ℚ) : ∀ b l, fU k D s b l = fU k D s b 0 + (fU k D s b 1 - fU k D s b 0) * l := by
  intro b l; unfold fU; ring
theorem fV_b (k D s : ℚ) : ∀ b l, fV k D s b l = fV k D s 0 l + (fV k D s 1 l - fV k D s 0 l) * b := by
  intro b l; unfold fV; ring
theorem fV_l (k D s : ℚ) : ∀ b l, fV k D s b l = fV k D s b 0 + (fV k D s b 1 - fV k D s b 0) * l := by
  intro b l; unfold fV; ring

theorem lden_pos (k D s : ℤ) (hden : 0 < k - 2 * s * s - 2 * s) : 0 < lden k D s := by
  unfold lden; split_ifs <;> omega

theorem lnum_bound (k D s a L0 : ℤ) (hs : 0 ≤ s) (hL2 : L0 ≤ a * D)
    (hL3 : 0 < s → a * (k - s) * (k - (D + s * s + s)) ≤ (a * k - L0) * (k - 2 * s * s - 2 * s)) :
    L0 * lden k D s ≤ a * lnum k D s := by
  unfold lden lnum
  split_ifs with h0 h1
  · linarith
  · linarith
  · have := hL3 (by omega); linarith

theorem sOK_sound (k D s : ℤ) (hs : 0 ≤ s) (h : sOK k D s = true) : SecHyp k D s := by
  simp only [sOK, uvAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, hden⟩, hu⟩ := h
  refine ⟨h1, h2, fun b a L0 hb ha hsb hL1 hL2 hL3 => ?_⟩
  have hld := lden_pos k D s hden
  have ha0 : 0 < a := by omega
  have hlb := lnum_bound k D s a L0 hs hL2 hL3
  -- (b + 2s) * a ≤ 2 L0
  have hA : (b + 2 * s) * a ≤ 2 * L0 := by
    have : a - 1 = b + 2 * s := by omega
    rw [← this, mul_comm]; exact hL1
  have hbl : (b + 2 * s) * lden k D s ≤ 2 * lnum k D s := by
    have : a * ((b + 2 * s) * lden k D s) ≤ a * (2 * lnum k D s) := by nlinarith
    exact le_of_mul_le_mul_left this ha0
  have hbB : b ≤ bmaxC k D s := by
    unfold bmaxC
    refine le_min (by omega) ?_
    rw [Int.le_ediv_iff_mul_le hld]; linarith
  -- rational positions
  have hqa : (0 : ℚ) < a := by exact_mod_cast ha0
  have hqd : (0 : ℚ) < lden k D s := by exact_mod_cast hld
  have hlm : (L0 : ℚ) / a ≤ (lnum k D s : ℚ) / lden k D s := by
    rw [div_le_div_iff₀ hqa hqd]; rw [mul_comm ((lnum k D s : ℤ) : ℚ)]; exact_mod_cast hlb
  have hl1 : ((2 * s + b : ℤ) : ℚ) / ((2 : ℤ) : ℚ) ≤ (L0 : ℚ) / a := by
    rw [div_le_div_iff₀ (by norm_num) hqa]
    have : ((2 * s + b) * a : ℤ) ≤ L0 * 2 := by linarith
    exact_mod_cast this
  have hl0 : ((s : ℤ) : ℚ) / ((1 : ℤ) : ℚ) ≤ (L0 : ℚ) / a := by
    refine le_trans ?_ hl1
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : (s * 2 : ℤ) ≤ (2 * s + b) * 1 := by linarith
    exact_mod_cast this
  have hqb0 : (0 : ℚ) ≤ b := by exact_mod_cast hb
  have hqbB : (b : ℚ) ≤ bmaxC k D s := by exact_mod_cast hbB
  rw [uv_iff _ _ _ _ _ _ ha0]
  rcases hu with (hu | hu) | hu
  · exfalso
    have : s * lden k D s ≤ lnum k D s := by nlinarith
    omega
  · obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hu
    rw [uvB_iff, uv_iff _ _ _ _ _ _ one_pos] at c1 c3
    rw [uvB_iff, uv_iff _ _ _ _ _ _ hld] at c2 c4
    push_cast at c1 c2 c3 c4 hl0 ⊢
    refine ⟨bilin (fU k D s) (fU_b k D s) (fU_l k D s) _ _ _ _ _ c1.1 c2.1 c3.1 c4.1
      hqb0 hqbB (by simpa using hl0) hlm, ?_⟩
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · right
      exact bilin (fV k D s) (fV_b k D s) (fV_l k D s) _ _ _ _ _ (c1.2.resolve_left hs0)
        (c2.2.resolve_left hs0) (c3.2.resolve_left hs0) (c4.2.resolve_left hs0)
        hqb0 hqbB (by simpa using hl0) hlm
  · have hmem : b.toNat ∈ List.range ((bmaxC k D s).toNat + 1) := by
      rw [List.mem_range]; omega
    have hbt : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
    have c := hu _ hmem
    rw [hbt, uvB_iff, uvB_iff, uv_iff _ _ _ _ _ _ (by norm_num),
      uv_iff _ _ _ _ _ _ hld] at c
    obtain ⟨c1, c2⟩ := c
    push_cast at c1 c2 hl1 ⊢
    refine ⟨pos_affine_fn (fU k D s b) (fun l => fU_l k D s b l) _ _ _ c1.1 c2.1 hl1 hlm, ?_⟩
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · exact Or.inr (pos_affine_fn (fV k D s b) (fun l => fV_l k D s b l) _ _ _
        (c1.2.resolve_left hs0) (c2.2.resolve_left hs0) hl1 hlm)

theorem checkD_sound (k D : ℤ) (h : ℕ) (hc : checkD k D h = true) : NumHyp k D := by
  simp only [checkD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hD, h1⟩, h2⟩, hall⟩ := hc
  have key : ∀ s : ℤ, 0 ≤ s → s ≤ smaxC k D h → SecHyp k D s := by
    intro s hs hsm
    have hmem : s.toNat ∈ List.range ((smaxC k D h).toNat + 1) := by
      rw [List.mem_range]; omega
    have := hall _ hmem
    rw [Int.toNat_of_nonneg hs] at this
    exact sOK_sound k D s hs this
  refine ⟨hD, h1, h2, ?_⟩
  unfold smaxC at key
  split_ifs at key with hh
  · simp only [hOK, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨hh1, ⟨hA, hB⟩, hC⟩ := hh
    left
    refine ⟨h, hh1, hA, hB, hC, fun s hs hsD hsh => key s hs (le_min hsD ?_)⟩
    have : (0 : ℤ) < 2 * (h : ℤ) := by omega
    rw [Int.le_ediv_iff_mul_le this]; linarith
  · right; exact fun s hs hsD => key s hs hsD

theorem checkK_sound (k : ℕ) (hc : checkK k = true) : NumHyp k ((E k : ℤ) - 2) := by
  simp only [checkK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hB, hc⟩ := hc
  rw [E_eq_Ecb k _ hB, ← EcbC_eq]
  exact checkD_sound _ _ _ hc

theorem checkRange_sound (lo len : ℕ) (hc : checkRange lo len = true) (k : ℕ) (h1 : lo ≤ k)
    (h2 : k < lo + len) : checkK k = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at hc
  have := hc (k - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

theorem checkRange_add (lo m n : ℕ) (h1 : checkRange lo m = true)
    (h2 : checkRange (lo + m) n = true) : checkRange lo (m + n) = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at *
  intro i hi
  by_cases him : i < m
  · exact h1 i him
  · have := h2 (i - m) (by omega)
    rwa [show lo + m + (i - m) = lo + i by omega] at this

end TournamentPartition
