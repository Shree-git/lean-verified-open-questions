import Lemmas.Lifts

namespace GaussVanishing
open Finset

theorem scale_down (w m : ℕ) (hm : 0 < m) (x : ℤ) :
    (root (w*m) ^ x)^m = root w ^ x := by
  rw [← e_div, ← e_div]
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem split_zero (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w m P : ℕ)
    (hw : 0 < w) (hm : 0 < m) (hP : 0 < P)
    (hc : Nat.Coprime w m) (hPW : Nat.Coprime (w*m) P)
    (hV : ∀ k ∈ s, V k ^ P = 1)
    (hz : ∑ k ∈ s, V k * root (w*m) ^ f k = 0) :
    ∑ k ∈ s, V k * root m ^ f k * root w ^ f k = 0 := by
  have h := freq_zero s f V (w*m) P (w+m) (Nat.mul_pos hw hm) hP hPW
    ((Nat.coprime_self_add_left.mpr hc.symm).mul_right (Nat.coprime_add_self_left.mpr hc)) hV hz
  unfold freq at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  have h₁ : (root (w*m) ^ f k)^w = root m ^ f k := by
    rw [Nat.mul_comm w m, scale_down m w hw]
  rw [pow_add, h₁, scale_down w m hm, mul_assoc]

theorem all_fibres_zero (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w : ℕ)
    (hw : 0 < w) (hz : ∀ x, fibre s f V w x = 0) :
    ∑ k ∈ s, V k = 0 := by
  letI : NeZero w := ⟨hw.ne'⟩
  rw [← sum_fiberwise s (fun k => (f k : ZMod w)) V]
  apply sum_eq_zero
  intro x _
  have h := hz x.val
  unfold fibre at h
  rw [← h]
  apply sum_congr _ fun _ _ => rfl
  ext k
  simp only [mem_filter]
  congr 1
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val, eq_comm]

end GaussVanishing
