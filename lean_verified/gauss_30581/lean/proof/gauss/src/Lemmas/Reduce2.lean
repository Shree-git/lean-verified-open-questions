import Lemmas.Goals

/-!
Reduce2: conjecture 9.2 (Goal2) from assertion B (GoalB): the alternating sum modulo `w` is the
`B`-sum modulo `2w` with `u = 2a`, `b = w`, centre `d = w`.
-/

open Complex Finset

noncomputable section

namespace GaussVanishing

theorem red2_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem red2_e_half_int (k : ℤ) : e ((k : ℝ) / 2) = (-1 : ℂ) ^ k := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / 2 : ℝ) : ℂ))
      = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem red2_T2sum_eq_twistedSum (a : ℤ) (w : ℕ) (hw0 : w ≠ 0) (k0 : ℤ) (L : ℕ) :
    T2sum a w k0 L = twistedSum 1 (2 * a) (w : ℤ) (2 * w) k0 L := by
  unfold T2sum twistedSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_zpow, one_mul, ← red2_e_half_int, ← red2_e_add]
  congr 1
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast hw0
  push_cast
  field_simp

/-- `2w ∣ x ↔ 2 ∣ x ∧ w ∣ x` for odd `w`. -/
theorem red2_two_mul_dvd_iff {w : ℕ} (hw : Odd w) (x : ℤ) :
    (2 * (w : ℤ)) ∣ x ↔ 2 ∣ x ∧ (w : ℤ) ∣ x := by
  obtain ⟨m, hm⟩ := hw
  have hcop : IsCoprime (2 : ℤ) (w : ℤ) := ⟨-(m : ℤ), 1, by rw [hm]; push_cast; ring⟩
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right 2 _) h, dvd_trans (dvd_mul_left _ 2) h⟩
  · rintro ⟨h1, h2⟩
    exact hcop.mul_dvd h1 h2

theorem reduce2 (hB : GoalB) : Goal2 := by
  intro w hw a ha k0 L
  have hw0 : w ≠ 0 := by obtain ⟨m, hm⟩ := hw; omega
  have hdiv2 : (2 * w) / 2 = w := by omega
  have hgcd : Int.gcd (2 * a) w = 1 := by
    have h1 : IsCoprime a (w : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
    obtain ⟨m, hm⟩ := hw
    have h2 : IsCoprime (2 : ℤ) (w : ℤ) := ⟨-(m : ℤ), 1, by rw [hm]; push_cast; ring⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp (h2.mul_left h1)
  have hwodd : Odd (w : ℤ) := by
    obtain ⟨m, hm⟩ := hw
    exact ⟨m, by rw [hm]; push_cast; ring⟩
  have key := hB 1 w (2 * w) hw (by ring) (2 * a) (w : ℤ)
    (Or.inr ⟨rfl, hgcd, even_two_mul a, hwodd⟩) (w : ℤ) hwodd
    (by rw [hdiv2]; exact ⟨a, by push_cast; ring⟩) k0 L
  rw [red2_T2sum_eq_twistedSum a w hw0, key]
  push_cast
  rw [red2_two_mul_dvd_iff hw, red2_two_mul_dvd_iff hw]
  unfold dcentre
  have hsub : ((w : ℤ) ∣ 2 * k0 + (L : ℤ) - 1 - (w : ℤ)) ↔ (w : ℤ) ∣ 2 * k0 + (L : ℤ) - 1 :=
    dvd_sub_self_right
  rw [hsub]
  obtain ⟨m, hm⟩ := hw
  have hev : Even L ↔ (2 : ℤ) ∣ (L : ℤ) := by
    rw [Nat.even_iff]
    omega
  have hev2 : Even L ↔ (2 : ℤ) ∣ 2 * k0 + (L : ℤ) - 1 - (w : ℤ) := by
    rw [hev, hm]
    push_cast
    constructor <;> intro h <;> omega
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hev.mpr h1, Or.inl h2⟩
    · exact ⟨hev2.mpr h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨hev.mp h1, h2⟩
    · exact Or.inr ⟨hev2.mp h1, h2⟩

end GaussVanishing
