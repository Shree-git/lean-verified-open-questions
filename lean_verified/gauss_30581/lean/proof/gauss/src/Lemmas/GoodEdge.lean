import Lemmas.NormalizeA

namespace GaussVanishing
open Finset

variable {K : Type} [Field K]

theorem slice_succ (w P : ℕ) (hw : 0 < w) (hp : 3 ≤ P) (hc : Nat.Coprime P w)
    (a : ℤ) (L : ℕ) (z : K) (hz : IsPrimitiveRoot z P) (x : ℤ)
    (ha : ¬(w : ℤ) ∣ x+1-a) (hb : ¬(w : ℤ) ∣ x+1-(a+L)) :
    slice w a L z (x+1) = z * slice w a L z x := by
  have hn := (hz.isUnit (by omega)).ne_zero
  apply mul_left_cancel₀ (sub_ne_zero.mpr ((hz.pow_of_coprime w hc.symm).ne_one (by omega)).symm)
  rw [mul_left_comm (1-z^w) z, slice_formula w hw a L z hn, slice_formula w hw a L z hn,
    first_succ _ hw a x ha, first_succ _ hw (a+L) x hb, zpow_add₀ hn, zpow_add₀ hn, zpow_one]
  ring

theorem bad_edge (w p P : ℕ) (hw : 0 < w) (hp : 3 ≤ P) (hc : Nat.Coprime P w)
    (a : ℤ) (L : ℕ) (hl : 2*L ≤ P*w)
    (z : K) (hz : IsPrimitiveRoot z P) (he : Paired p w a L z)
    (x : ℤ) (hx : a ≤ x) (hx' : x+1 < a+w) (hx'' : x < a+L)
    (hu : ¬(p : ℤ) ∣ x) (hu' : ¬(p : ℤ) ∣ x+1) :
    (w : ℤ) ∣ x+1-(a+L) ∨ (w : ℤ) ∣ -x-a ∨ (w : ℤ) ∣ -x-(a+L) := by
  by_contra! h
  have ha : ¬(w : ℤ) ∣ x+1-a := by
    intro hd
    have := small_dvd hd (by omega) (by omega)
    omega
  have h₁ := slice_succ w P hw hp hc a L z hz x ha h.1
  have h₂ := slice_succ w P hw hp hc a L z hz (-(x+1)) (by simpa using h.2.1)
    (by simpa using h.2.2)
  rw [show -(x+1)+1 = -x by ring] at h₂
  have hs := slice_nonzero w P hw hp hc a L hl z hz x
    (by rw [first_eq w hw a x x hx (by omega) (by simp)]; exact hx'')
  have hpow : z^2 = 1 := by
    apply mul_right_cancel₀ hs
    linear_combination -he.1 x hu + h₂ + z * he.1 (x+1) hu' - z*h₁
  exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) hpow

theorem unit_triple (p : ℕ) (hp : 3 ≤ p) (x : ℤ) :
    ∃ y : ℤ, x ≤ y ∧ y ≤ x+2 ∧ ¬(p : ℤ) ∣ y ∧ ¬(p : ℤ) ∣ y+1 := by
  have diff (a b : ℤ) (h : a < b) (hh : b ≤ a+2)
      (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
    have := small_dvd (dvd_sub hb ha) (by omega) (by omega)
    omega
  by_cases h : (p : ℤ) ∣ x+1
  · refine ⟨x+2,by omega,le_rfl, diff _ _ (by omega) (by omega) h,
      diff _ _ (by omega) (by omega) h⟩
  by_cases h' : (p : ℤ) ∣ x
  · exact ⟨x+1,by omega,by omega,h,diff _ _ (by omega) (by omega) h'⟩
  exact ⟨x,le_rfl,by omega,h',h⟩

theorem large_edges (w p P : ℕ) (hw : 12 < w) (hp : 3 ≤ P) (hp' : 3 ≤ p)
    (hc : Nat.Coprime P w) (a : ℤ) (L : ℕ) (hl : 2*L ≤ P*w) (hL : 12 ≤ L)
    (z : K) (hz : IsPrimitiveRoot z P) (he : Paired p w a L z) : False := by
  have hh (x : ℤ) (h : a ≤ x) (h' : x ≤ a+9) :
      ∃ y : ℤ, x ≤ y ∧ y ≤ x+2 ∧
        (y = firstAt w a (a+L-1) ∨ y = firstAt w a (-a) ∨ y = firstAt w a (-(a+L))) := by
    obtain ⟨y,hy,hy',hu,hu'⟩ := unit_triple p hp' x
    refine ⟨y,hy,hy',?_⟩
    have hy₁ : a ≤ y := by omega
    have hy₂ : y < a+w := by omega
    have hw' : 0 < w := by omega
    rcases bad_edge w p P hw' hp hc a L hl z hz he y hy₁ (by omega) (by omega) hu hu' with h₁|h₂|h₃
    · exact .inl (first_eq w hw' _ _ _ hy₁ hy₂ (by convert h₁ using 1; ring)).symm
    · exact .inr (.inl (first_eq w hw' _ _ _ hy₁ hy₂
        (by convert dvd_neg.mpr h₂ using 1; ring)).symm)
    · exact .inr (.inr (first_eq w hw' _ _ _ hy₁ hy₂
        (by convert dvd_neg.mpr h₃ using 1; ring)).symm)
  obtain ⟨x₁,h₁,h₁',e₁⟩ := hh a le_rfl (by omega)
  obtain ⟨x₂,h₂,h₂',e₂⟩ := hh (a+3) (by omega) (by omega)
  obtain ⟨x₃,h₃,h₃',e₃⟩ := hh (a+6) (by omega) (by omega)
  obtain ⟨x₄,h₄,h₄',e₄⟩ := hh (a+9) (by omega) le_rfl
  omega

end GaussVanishing
