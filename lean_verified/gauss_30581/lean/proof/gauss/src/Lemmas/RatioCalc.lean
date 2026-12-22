import Lemmas.Bridge

namespace GaussVanishing
open Real Set

theorem cot_decrease : StrictAntiOn (fun x : ℝ => x*cos x/sin x) (Ioo 0 π) := by
  have h (x : ℝ) (hx : x ∈ Ioo 0 π) := ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).div
    (hasDerivAt_sin x) (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(h x hx).deriv,Pi.mul_apply]
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hlt := (mul_le_of_le_one_left hs.le (cos_le_one x)).trans_lt (sin_lt hx.1)
  linear_combination hlt - x * cos_sq_add_sin_sq x

theorem ratio_decrease (z : ℝ) (hz : 2 ≤ z) :
    StrictAntiOn (fun x => sin (z*x)/sin x) (Ioo 0 (π/z)) := by
  have hp : 0 < z := by linarith
  have h₁ (x : ℝ) (hx : x ∈ Ioo 0 (π/z)) : x ∈ Ioo 0 π ∧ z*x ∈ Ioo 0 π ∧ x < z*x := by
    have := (lt_div_iff₀ hp).mp hx.2
    have hh := hx.1
    constructor <;> simp only [mem_Ioo] <;> constructor <;> first | nlinarith | constructor <;> nlinarith
  have d (x : ℝ) (hx : x ∈ Ioo 0 (π/z)) :=
    ((hasDerivAt_id' x).const_mul z).sin.div (hasDerivAt_sin x)
      (sin_pos_of_pos_of_lt_pi hx.1 (h₁ x hx).1.2).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(d x hx).deriv]
  obtain ⟨hu,hv,hw⟩ := h₁ x hx
  have hs := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have e := (div_lt_div_iff₀ (sin_pos_of_pos_of_lt_pi hv.1 hv.2) hs).mp (cot_decrease hu hv hw)
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply lt_of_mul_lt_mul_left _ hu.1.le
  linear_combination e

theorem ratio_trig (z a x : ℝ) (hz : 2 ≤ z) (ha : 0 < a) (hz' : z*a ≤ π/2)
    (hax : a < x) (hx : x ≤ π/2) :
    |sin (z*x)|/|sin x| < |sin (z*a)|/|sin a| := by
  have h := ratio_decrease z hz
  have hp : 0 < z := by linarith
  have hπ := pi_pos
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsx := sin_pos_of_pos_of_lt_pi (ha.trans hax) (by linarith)
  rw [abs_of_pos hsa,abs_of_pos hsx,abs_of_pos (sin_pos_of_pos_of_lt_pi (mul_pos hp ha) (by linarith : z*a < π))]
  have hm : a ∈ Ioo 0 (π/z) := ⟨ha,(lt_div_iff₀ hp).mpr (by nlinarith)⟩
  by_cases he : x < π/z
  · have := (lt_div_iff₀ hp).mp he
    rw [abs_of_pos (sin_pos_of_pos_of_lt_pi (mul_pos hp (ha.trans hax)) (by nlinarith : z*x < π))]
    exact h hm ⟨ha.trans hax,he⟩ hax
  let b := (π/2)/z
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < π/z := div_lt_div_of_pos_right (by linarith) hp
  have ha' : a ≤ b := (le_div_iff₀ hp).mpr (by nlinarith)
  have hbx : b < x := by linarith
  have hsb := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hy := h.antitoneOn hm ⟨hb,hb'⟩ ha'
  change sin (z*b)/sin b ≤ _ at hy
  rw [show z*b=π/2 by unfold b; field_simp,sin_pi_div_two] at hy
  apply lt_of_lt_of_le _ hy
  apply (div_lt_div_iff₀ hsx hsb).mpr
  rw [one_mul]
  exact (mul_le_of_le_one_left hsb.le (abs_sin_le_one _)).trans_lt
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx hbx)

theorem root_sine (N : ℕ) (x : ℤ) :
    ‖1-root N ^ x‖ = 2*|sin ((x:ℝ)*(π/N))| := by
  rw [norm_sub_rev,← e_div]
  unfold e
  have e : 2*(π:ℂ)*Complex.I*((x:ℝ)/N : ℝ) =
      Complex.I*((2*((x:ℝ)*(π/N)) : ℝ) : ℂ) := by push_cast; ring
  rw [e,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

end GaussVanishing
