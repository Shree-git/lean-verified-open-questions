import Lemmas.MainArg
import Lemmas.EArith
import Lemmas.Lower

/-!
# The numeric hypotheses for `k ≥ 6912` (AI checks only)

Write `k = 4κ³` with real `κ ≥ 12`. Every bound reduces to a polynomial inequality in `κ`
whose expansion at `κ = 12 + u` has only positive coefficients.
-/

namespace TournamentPartition

/-! ### Polynomial facts in `κ` (with `Δ = 1.733 κ + 1`) -/

theorem polyF1 (κ : ℝ) (hκ : 12 ≤ κ) :
    4*(1733/1000*κ+1)^2 < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF2 (κ : ℝ) (hκ : 12 ≤ κ) :
    3*(1733/1000*κ+1)^2+3*(1733/1000*κ+1)+2 < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF3 (κ : ℝ) (hκ : 12 ≤ κ) :
    4*(1733/1000*κ+1)^2+(1733/1000*κ+1)+1 < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF4 (κ : ℝ) (hκ : 12 ≤ κ) :
    ((1733/1000*κ+1)^2+1)*(4*κ^3) < ((4*κ^3)-(1733/1000*κ+1)^2)*((4*κ^3)-2*(1733/1000*κ+1)^2-3*(1733/1000*κ+1)-2) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF5 (κ : ℝ) (hκ : 12 ≤ κ) :
    3*(1733/1000*κ+1)^2+2*(1733/1000*κ+1)+3/4 < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF6 (κ : ℝ) (hκ : 12 ≤ κ) :
    2*(1733/1000*κ+1)^2+4*(1733/1000*κ+1)+11/4 < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF7 (κ : ℝ) (hκ : 12 ≤ κ) :
    4*((1733/1000*κ+1)^2+2*(1733/1000*κ+1)+3/4) < (4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF8 (κ : ℝ) (hκ : 12 ≤ κ) :
    2*(4*κ^3)*(1733/1000*κ+1)^2 < ((4*κ^3)-4*(1733/1000*κ+1)^2)*((4*κ^3)-2*(1733/1000*κ+1)^2-2*(1733/1000*κ+1)-3/4) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF9 (κ : ℝ) (hκ : 12 ≤ κ) :
    4*(4*κ^3)*(1733/1000*κ+1)^3 < 1299/250*((4*κ^3)-2*(1733/1000*κ+1)^2-4*(1733/1000*κ+1)-3/2)*(3*(4*κ^3)-22*(1733/1000*κ+1)^2-6*(1733/1000*κ+1)-9/4) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

theorem polyF10 (κ : ℝ) (hκ : 12 ≤ κ) :
    22*(1733/1000*κ+1)^2+6*(1733/1000*κ+1)+9/4 < 3*(4*κ^3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ κ = 12 + u := ⟨κ - 12, by linarith, by ring⟩
  rw [← sub_pos]; ring_nf; positivity

/-! ### The bound on `E` -/

theorem foldr_min_le (l : List ℕ) (k x : ℕ) (hx : x ∈ l) : l.foldr min k ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem E_le_sterm (k s : ℕ) (hs : s ≤ k) : E k ≤ sterm k s := by
  rw [E_eq_Ecb k (k + 1) (by nlinarith)]
  unfold Ecb
  apply foldr_min_le
  exact List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩

theorem E_le_s (k s : ℕ) (hs : s ≤ k) : E k ≤ s * s + (k - s) / (2 * s + 1) + s + 1 := by
  have := E_le_sterm k s hs
  unfold sterm at this
  have : min ((k - s) % (2 * s + 1)) (2 * s + 2 - (k - s) % (2 * s + 1)) ≤ s + 1 := by omega
  omega

theorem E_real_bound (k : ℕ) (κ : ℝ) (hκ : 12 ≤ κ) (hk : (k : ℝ) = 4 * κ ^ 3) :
    (E k : ℝ) < 3 * κ ^ 2 + 3 * κ + 3 := by
  set s := ⌈κ⌉₊ with hsdef
  have hs1 : κ ≤ (s : ℝ) := Nat.le_ceil κ
  have hs2 : (s : ℝ) < κ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hsk : s ≤ k := by
    have h12 : (144 : ℝ) ≤ κ * κ := by nlinarith
    have h3 : 144 * κ ≤ κ ^ 3 := by nlinarith
    have : (s : ℝ) ≤ k := by rw [hk]; nlinarith
    exact_mod_cast this
  have hE := E_le_s k s hsk
  set q := (k - s) / (2 * s + 1)
  have hq : q * (2 * s + 1) ≤ k := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hqr : (q : ℝ) * (2 * s + 1) ≤ k := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hq2 : (q : ℝ) < 2 * κ ^ 2 := by
    by_contra hc
    push Not at hc
    have : 2 * κ ^ 2 * (2 * κ + 1) ≤ (q : ℝ) * (2 * s + 1) := by
      apply mul_le_mul hc (by linarith) (by positivity) hq0
    nlinarith
  have hEr : (E k : ℝ) ≤ (s : ℝ) * s + q + s + 1 := by exact_mod_cast hE
  nlinarith

/-! ### Real-number forms of (U) and (V) -/

theorem U_real (k D s b a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hsb : 2 * s + b ≤ 2 * D) (hDs : D + s * s + s ≤ k) (h4 : 4 * D ≤ k)
    (hkey : 2 * k * D < (k - 4 * D) * (k - (D + s * s + s))) :
    2 * k * (D + s * s + s) * a - 2 * k * L <
      2 * k * a * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * L + (k - (D + s * s + s)) * a) := by
  have hk0 : 0 ≤ k := by nlinarith
  have h1 : (k - 4 * D) * (k - (D + s * s + s)) ≤ (k - 2 * s - 2 * b) * (k - (D + s * s + s)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : 0 ≤ k - 2 * s - 2 * b := by linarith
  have h3 : 0 ≤ 2 * (s + 1) * (k - 2 * s - 2 * b) * L := by
    apply mul_nonneg (mul_nonneg (by linarith) h2) hL
  have h4' : 0 < a * ((k - 4 * D) * (k - (D + s * s + s)) - 2 * k * D) := mul_pos ha (by linarith)
  have h5 : a * ((k - 4 * D) * (k - (D + s * s + s))) ≤ a * ((k - 2 * s - 2 * b) * (k - (D + s * s + s))) :=
    mul_le_mul_of_nonneg_left h1 ha.le
  have h6 : 0 ≤ k * a * (s * s + s) := by positivity
  have h7 : 0 ≤ k * L := mul_nonneg hk0 hL
  nlinarith

theorem V_real (k D s b a L : ℝ) (hs : 1 ≤ s) (hb : 0 ≤ b) (hsb : 2 * s + b ≤ 2 * D)
    (ha : 0 < a) (hL : 0 ≤ L) (hLD : L ≤ a * D) (hDk : D ≤ k)
    (hL3 : a * (k - s) * (k - (D + s * s + s)) ≤ (a * k - L) * (k - 2 * s * s - 2 * s))
    (hden : 0 < k - 2 * s * s - 2 * s) (h4s : 4 * s * (s + 1) ≤ k) (hDs : D + s * s + s ≤ k)
    (hQ : 2 * s * k * (D - s * s) < (k - 2 * s * s - 2 * s) * (3 * (k - (D + s * s + s)) - 16 * D)) :
    2 * (k - 2 * s) * ((D + s * s + s) * a - L) <
      (k - 2 * b) * ((k - (D + s * s + s)) * a + 2 * s * (k * a - L))
        - 2 * (k - 2 * s) * a * (k - 2 * s - 2 * b) * (s - 1) := by
  set Ds := D + s * s + s with hDsdef
  set den := k - 2 * s * s - 2 * s with hdendef
  set Wa := (k - Ds) * a + 2 * s * (k * a - L) with hWa
  have hp : 0 < k - 2 * s := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have hkaL : 0 ≤ k * a - L := by nlinarith
  have hW0 : 0 ≤ Wa := by
    have : 0 ≤ (k - Ds) * a := mul_nonneg (by linarith) ha.le
    have : 0 ≤ 2 * s * (k * a - L) := mul_nonneg (by linarith) hkaL
    linarith
  have hW1 : Wa ≤ 2 * (s + 1) * (k - 2 * s) * a := by
    have : 0 ≤ Ds * a := mul_nonneg (by nlinarith) ha.le
    have : 0 ≤ s * L := mul_nonneg (by linarith) hL
    nlinarith
  have hW2 : -(4 * b * (s + 1) * (k - 2 * s) * a) ≤ (2 * s - 2 * b) * Wa := by
    rcases le_total b s with hbs | hbs
    · have : 0 ≤ (2 * s - 2 * b) * Wa := mul_nonneg (by linarith) hW0
      have : 0 ≤ 4 * b * (s + 1) * (k - 2 * s) * a := by
        apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hp.le) ha.le
      linarith
    · have h1 : (2 * s - 2 * b) * (2 * (s + 1) * (k - 2 * s) * a) ≤ (2 * s - 2 * b) * Wa :=
        mul_le_mul_of_nonpos_left hW1 (by linarith)
      have h2 : 0 ≤ 2 * s * (2 * (s + 1) * (k - 2 * s) * a) := by
        apply mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) hp.le) ha.le)
      nlinarith
  -- the bracket
  have hnum : L * den ≤ a * (k * (D - s * s) - s * Ds) := by nlinarith
  have hnum2 : L * den ≤ a * (k * (D - s * s)) := by
    have : 0 ≤ a * (s * Ds) := mul_nonneg ha.le (mul_nonneg (by linarith) (by nlinarith))
    nlinarith
  have hsL : 2 * s * L < a * (3 * (k - Ds) - 16 * D) := by
    have h1 : den * (2 * s * L) ≤ a * (2 * s * k * (D - s * s)) := by nlinarith
    have h2 : a * (2 * s * k * (D - s * s)) < a * (den * (3 * (k - Ds) - 16 * D)) :=
      mul_lt_mul_of_pos_left hQ ha
    have h3 : den * (2 * s * L) < den * (a * (3 * (k - Ds) - 16 * D)) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hden.le
  have hbr : 0 < a * (3 * k - 3 * Ds - 8 * b + 4 * s * s - 4 * s) - 2 * (s - 1) * L := by
    have : 0 ≤ a * (4 * s * s - 4 * s) := mul_nonneg ha.le (by nlinarith)
    have : a * (8 * b) ≤ a * (16 * D) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    nlinarith
  have hfin : 0 < (k - 2 * s) * (a * (3 * k - 3 * Ds - 8 * b + 4 * s * s - 4 * s) - 2 * (s - 1) * L) :=
    mul_pos hp hbr
  have hid : (k - 2 * b) * Wa - 2 * (k - 2 * s) * a * (k - 2 * s - 2 * b) * (s - 1)
      - 2 * (k - 2 * s) * (Ds * a - L)
      = (k - 2 * s) * (a * (3 * k - 3 * Ds - 8 * b + 4 * s * s - 4 * s) - 2 * (s - 1) * L)
        + ((2 * s - 2 * b) * Wa + 4 * b * (s + 1) * (k - 2 * s) * a) := by
    rw [hWa]; ring
  nlinarith

/-- `s (D - s²) ≤ 2 (D/3)^{3/2}`, squared. -/
theorem cube_bound (D s : ℝ) (h : s * s < D) :
    27 * (s * (D - s * s)) ^ 2 ≤ 4 * D ^ 3 := by
  have : 0 ≤ (D - 3 * s * s) ^ 2 * (4 * D - 3 * s * s) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith

/-! ### Assembly -/

set_option maxHeartbeats 1000000 in
theorem large_numhyp (k : ℕ) (hk : 6912 ≤ k) : NumHyp k ((E k : ℤ) - 2) := by
  obtain ⟨κ, hκ0, hκ3⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ^ 3 = (k : ℝ) / 4 :=
    ⟨((k : ℝ) / 4) ^ (((3 : ℕ) : ℝ)⁻¹), Real.rpow_nonneg (by positivity) _,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have hkr : (k : ℝ) = 4 * κ ^ 3 := by linarith
  have hk' : (6912 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ : 12 ≤ κ := by
    by_contra hc
    push Not at hc
    have : κ ^ 3 < 12 ^ 3 := by gcongr
    linarith
  have hE2 : 2 ≤ E k := E_ge_two k (by omega)
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, E k = Dn + 2 := ⟨E k - 2, by omega⟩
  have hDz : ((E k : ℤ) - 2) = (Dn : ℤ) := by rw [hDn]; push_cast; ring
  rw [hDz]
  have hEr := E_real_bound k κ hκ hkr
  rw [hDn] at hEr
  push_cast at hEr
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1733 / 1000 * κ + 1 := ⟨_, rfl⟩
  have hD0 : (0 : ℝ) ≤ Dn := Nat.cast_nonneg _
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  have hX : (Dn : ℝ) ≤ Δ ^ 2 := by rw [hΔ]; nlinarith
  obtain ⟨δ, hδ0, hδsq⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ^ 2 = Dn :=
    ⟨Real.sqrt Dn, Real.sqrt_nonneg _, Real.sq_sqrt hD0⟩
  have hδΔ : δ ≤ Δ := by nlinarith
  have hm1 : Nat.sqrt Dn ^ 2 ≤ Dn := Nat.sqrt_le' Dn
  have hm2 : Dn < (Nat.sqrt Dn + 1) ^ 2 := Nat.lt_succ_sqrt' Dn
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt Dn := ⟨_, rfl⟩
  rw [← hm] at hm1 hm2
  have hm1r : (m : ℝ) ^ 2 ≤ Dn := by exact_mod_cast hm1
  have hm2r : (Dn : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmδ : (m : ℝ) ≤ δ := by nlinarith
  have hδh : δ < (m : ℝ) + 1 := by nlinarith
  have hhh : ((m : ℝ) + 1) * ((m : ℝ) + 1) + ((m : ℝ) + 1) ≤ Dn + 3 * δ + 2 := by
    have := mul_le_mul hmδ hmδ hm0 hδ0
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hX0 : 0 ≤ Δ ^ 2 := sq_nonneg _
  have p1 := polyF1 κ hκ
  have p2 := polyF2 κ hκ
  have p3 := polyF3 κ hκ
  have p4 := polyF4 κ hκ
  have p5 := polyF5 κ hκ
  have p6 := polyF6 κ hκ
  have p7 := polyF7 κ hκ
  have p8 := polyF8 κ hκ
  have p9 := polyF9 κ hκ
  have p10 := polyF10 κ hκ
  simp only [← hΔ, ← hkr] at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  refine ⟨by positivity, ?_, ?_, Or.inl ⟨m + 1, by omega, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
  · rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
  · rw [← Int.cast_lt (R := ℝ)]; push_cast
    have a2 : 0 < (k : ℝ) - 2 * Δ ^ 2 - 3 * Δ - 2 := by linarith
    have b1 : (k : ℝ) - Δ ^ 2 ≤ k - Dn := by linarith
    have b2 : (k : ℝ) - 2 * Δ ^ 2 - 3 * Δ - 2 ≤
        k - (Dn + ((m : ℝ) + 1) * ((m : ℝ) + 1) + ((m : ℝ) + 1)) := by linarith
    have c1 := mul_le_mul b1 b2 a2.le (by linarith)
    have c2 : ((Dn : ℝ) + 1) * k ≤ (Δ ^ 2 + 1) * k := mul_le_mul_of_nonneg_right (by linarith) hk0
    linarith
  intro s hs hsD hsh
  have hsr0 : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hshr : 2 * ((m : ℝ) + 1) * s ≤ Dn + ((m : ℝ) + 1) * ((m : ℝ) + 1) := by
    have : ((2 * ((m + 1 : ℕ) : ℤ) * s : ℤ) : ℝ) ≤
        (((Dn : ℤ) + ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsh
    push_cast at this; linarith
  have hsδ : (s : ℝ) ≤ δ + 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hδh.le hδ0
    have h3 := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ δ + 1 by linarith)
      (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith)
    have h2 : ((m : ℝ) + 1) * (2 * s) ≤ ((m : ℝ) + 1) * (2 * δ + 1) := by linarith
    have := le_of_mul_le_mul_left h2 (by linarith)
    linarith
  have hS : (s : ℝ) * s + s ≤ Dn + 2 * δ + 3 / 4 := by
    have := mul_le_mul hsδ hsδ hsr0 (by linarith)
    linarith
  refine ⟨?_, ?_, fun b a L0 hb ha hsb hL1 hL2 hL3 => ?_⟩
  · rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  · rw [← Int.cast_lt (R := ℝ)]; push_cast
    have c1 : 0 < (k : ℝ) - (Dn + s * s + s) - 2 * s - 1 := by linarith
    have c2 : 0 < (k : ℝ) * ((k : ℝ) - (Dn + s * s + s) - 2 * s - 1) := mul_pos (by linarith) c1
    have c3 : 0 ≤ (s : ℝ) * (Dn + s * s + s) := by positivity
    linarith
  have hbr : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have har : (a : ℝ) = b + 2 * s + 1 := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hsbr : 2 * (s : ℝ) + b ≤ 2 * Dn := by exact_mod_cast hsb
  have hL1r : (a : ℝ) * (a - 1) ≤ 2 * L0 := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) ≤ L0 := by
    have := mul_nonneg ha0.le (show (0 : ℝ) ≤ a - 1 by linarith)
    linarith
  have hL2r : (L0 : ℝ) ≤ a * Dn := by exact_mod_cast hL2
  have hDs : (Dn : ℝ) + s * s + s ≤ k := by linarith
  have h4 : 4 * (Dn : ℝ) ≤ k := by linarith
  unfold UVProp
  constructor
  · rw [← Int.cast_lt (R := ℝ)]; push_cast
    apply U_real (k : ℝ) Dn s b a L0 ha0 hL0 hbr hsr0 hsbr hDs h4
    have a2 : 0 < (k : ℝ) - 2 * Δ ^ 2 - 2 * Δ - 3 / 4 := by linarith
    have b1 : (k : ℝ) - 4 * Δ ^ 2 ≤ k - 4 * Dn := by linarith
    have b2 : (k : ℝ) - 2 * Δ ^ 2 - 2 * Δ - 3 / 4 ≤ k - (Dn + s * s + s) := by linarith
    have c1 := mul_le_mul b1 b2 a2.le (by linarith)
    have c2 : 2 * (k : ℝ) * Dn ≤ 2 * k * Δ ^ 2 := mul_le_mul_of_nonneg_left hX (by linarith)
    linarith
  · by_cases hs0 : s = 0
    · exact Or.inl hs0
    right
    have hs1 : (1 : ℝ) ≤ s := by
      have : (1 : ℤ) ≤ s := by omega
      exact_mod_cast this
    have hL3r : (a : ℝ) * (k - s) * (k - (Dn + s * s + s)) ≤ (a * k - L0) * (k - 2 * s * s - 2 * s) := by
      have h := hL3 (by omega)
      have : (((a * (k - s) * (k - (Dn + s * s + s))) : ℤ) : ℝ) ≤
          (((a * k - L0) * (k - 2 * s * s - 2 * s) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    have hden : 0 < (k : ℝ) - 2 * s * s - 2 * s := by linarith
    have h4s : 4 * (s : ℝ) * (s + 1) ≤ k := by linarith
    have hDk : (Dn : ℝ) ≤ k := by linarith
    rw [← Int.cast_lt (R := ℝ)]; push_cast
    apply V_real (k : ℝ) Dn s b a L0 hs1 hbr hsbr ha0 hL0 hL2r hDk hL3r hden h4s hDs
    have hA0 : 0 < (k : ℝ) - 2 * Δ ^ 2 - 4 * Δ - 3 / 2 := by linarith
    have hB0 : 0 < 3 * (k : ℝ) - 22 * Δ ^ 2 - 6 * Δ - 9 / 4 := by linarith
    have hA : (k : ℝ) - 2 * Δ ^ 2 - 4 * Δ - 3 / 2 ≤ k - 2 * s * s - 2 * s := by linarith
    have hB : 3 * (k : ℝ) - 22 * Δ ^ 2 - 6 * Δ - 9 / 4 ≤ 3 * (k - (Dn + s * s + s)) - 16 * Dn := by
      linarith
    have hAB := mul_le_mul hA hB hB0.le (by linarith)
    have hAB0 := mul_pos hA0 hB0
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k : ℝ) - 2 * Δ ^ 2 - 4 * Δ - 3 / 2) * (3 * (k : ℝ) - 22 * Δ ^ 2 - 6 * Δ - 9 / 4) :=
      ⟨_, rfl⟩
    rw [← hP] at hAB hAB0
    have p9' : 4 * (k : ℝ) * Δ ^ 3 < 1299 / 250 * P := by rw [hP]; linarith
    suffices hsuf : 2 * s * (k : ℝ) * (Dn - s * s) < P by linarith
    rcases le_or_gt (Dn : ℝ) (s * s) with hle | hlt
    · have : 2 * (s : ℝ) * k * (Dn - s * s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    · have hμ := cube_bound (Dn : ℝ) s hlt
      obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = s * ((Dn : ℝ) - s * s) := ⟨_, rfl⟩
      rw [← hμd] at hμ
      have hδ3 : δ ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ hδ0 hδΔ 3
      have e1 : 4 * (k : ℝ) * δ ^ 3 < 1299 / 250 * P := by
        have : 4 * (k : ℝ) * δ ^ 3 ≤ 4 * k * Δ ^ 3 := mul_le_mul_of_nonneg_left hδ3 (by linarith)
        linarith
      have hDr3 : (Dn : ℝ) ^ 3 = (δ ^ 3) ^ 2 := by rw [← hδsq]; ring
      rw [hDr3] at hμ
      have e2 : 27 * (2 * (k : ℝ) * μ) ^ 2 ≤ (4 * k * δ ^ 3) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 by positivity)
        nlinarith
      have hδ30 : 0 ≤ 4 * (k : ℝ) * δ ^ 3 := by positivity
      have e3 := mul_self_lt_mul_self hδ30 e1
      have e4 : (2 * (k : ℝ) * μ) ^ 2 < P ^ 2 := by nlinarith
      have e5 : 2 * (k : ℝ) * μ < P := by
        by_contra hc
        push Not at hc
        have := mul_self_le_mul_self hAB0.le hc
        nlinarith
      rw [hμd] at e5
      linarith

end TournamentPartition
