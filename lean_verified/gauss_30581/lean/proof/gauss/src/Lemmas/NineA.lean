import Lemmas.GoodEdge

namespace GaussVanishing
variable {K : Type} [Field K]

theorem nine_shift (P : ℕ) (hp : 3 ≤ P) (hc : Nat.Coprime P 9)
    (a : ℤ) (L : ℕ) (z : K) (hz : IsPrimitiveRoot z P) (he : Paired 3 9 a L z)
    (hl : 2*L ≤ P*9) (hL : 9 ≤ L) :
    (9 : ℤ) ∣ 5-a ∨ (9 : ℤ) ∣ 5-(a+L) := by
  by_contra! h
  have e := slice_succ 9 P (by decide) hp hc a L z hz 4 h.1 h.2
  norm_num at e
  have e' : slice 9 a L z (-4) = slice 9 a L z 5 := by
    unfold slice
    apply Finset.sum_congr _ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter]
    rw [show k-(-4) = k-5+(9:ℕ) by norm_num; ring, dvd_add_left (dvd_refl _)]
  have f := he.1 4 (by norm_num)
  rw [e', e, ← one_add_mul] at f
  have ne := slice_nonzero 9 P (by decide) hp hc a L hl z hz 4 (by
    have := (first_bounds 9 (by decide) a 4).2.1
    omega)
  have hn := (mul_eq_zero.mp f).resolve_right ne
  have hh : z = -1 := eq_neg_of_add_eq_zero_right hn
  exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) (by rw [hh]; ring)

theorem nine_order (P : ℕ) (hp : 3 ≤ P) (hc : Nat.Coprime P 9)
    (a : ℤ) (L : ℕ) (z : K) (hz : IsPrimitiveRoot z P) (he : Paired 3 9 a L z)
    (hl : 2*L ≤ P*9) (hL : 9 ≤ L) (h3 : 3 ∣ L) : P=4 := by
  have h := nine_shift P hp hc a L z hz he hl hL
  have hs (x : ℤ) (hx : ¬(3 : ℤ) ∣ x+1-a) :
      slice 9 a L z (x+1) = z * slice 9 a L z x :=
    slice_succ 9 P (by decide) hp hc a L z hz x (by omega) (by omega)
  have h₁ := hs 2 (by omega)
  have h₂ := hs 3 (by omega)
  have h₃ := hs (-4) (by omega)
  have h₄ := hs (-3) (by omega)
  norm_num at h₁ h₂ h₃ h₄
  have hf := he.1 2 (by norm_num)
  have hg := he.1 4 (by norm_num)
  have ne := slice_nonzero 9 P (by decide) hp hc a L hl z hz 2 (by
    have := (first_bounds 9 (by decide) a 2).2.1
    omega)
  have hh : z^4 = 1 := by
    apply mul_right_cancel₀ ne
    linear_combination -hf + h₄ + z*h₃ + z^2*hg - z^2*h₂ - z^3*h₁
  have := (hz.pow_eq_one_iff_dvd 4).mp hh
  have := Nat.le_of_dvd (by decide : 0 < 4) this
  interval_cases P
  · norm_num at hc
  · rfl

theorem nine_impossible (P : ℕ) (hp : 3 ≤ P) (hc : Nat.Coprime P 9)
    (a : ℤ) (L : ℕ) (z : K) (hz : IsPrimitiveRoot z P) (he : Paired 3 9 a L z)
    (hl : 2*L ≤ P*9) (hL : P*3 ≤ L) (hd : P*3 ∣ L) (h5 : P=4 → (10 : K) ≠ 0) : False := by
  have h := nine_shift P hp hc a L z hz he hl (by omega)
  have h3 : 3 ∣ L := (dvd_mul_left 3 P).trans hd
  have ht := nine_order P hp hc a L z hz he hl (by omega) h3
  subst P
  have h12 : L=12 := by omega
  subst L
  have hn := (hz.isUnit (by decide)).ne_zero
  have hsq : z^2 = -1 := by
    have heq : (z^2-1)*(z^2+1) = 0 := by linear_combination hz.pow_eq_one
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_left
      (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))))
  have e := congrArg (fun v : K => (1-z^9)*v) (he.1 4 (by norm_num))
  change (1-z^9)*(slice 9 a 12 z 4 + slice 9 a 12 z (-4)) = (1-z^9)*0 at e
  rw [mul_zero, mul_add, slice_formula 9 (by decide) a 12 z hn,
    slice_formula 9 (by decide) a 12 z hn] at e
  have hz' (b : ℤ) (x : ℤ) (i : ℕ) (hi : firstAt 9 b x = a+i) :
      z^firstAt 9 b x = z^a * z^(i%4) := by
    rw [hi, zpow_add₀ hn, zpow_natCast]
    exact congrArg _ (pow_eq_pow_of_modEq (by simp [Nat.ModEq] : i ≡ i%4 [MOD 4]) hz.pow_eq_one)
  have hf (b x : ℤ) := first_bounds 9 (by decide) b x
  have h₁ := hf a 4
  have h₂ := hf (a+((12 : ℕ) : ℤ)) 4
  have h₃ := hf a (-4)
  have h₄ := hf (a+((12 : ℕ) : ℤ)) (-4)
  have hn' := mul_ne_zero (zpow_ne_zero a hn) (h5 rfl)
  rcases h with h|h
  · rw [hz' _ _ 8 (by omega), hz' _ _ 17 (by omega), hz' _ _ 0 (by omega),
      hz' _ _ 18 (by omega)] at e
    norm_num [hsq] at e
    apply hn'
    linear_combination (3+z)*e + z^a*hsq
  · rw [hz' _ _ 2 (by omega), hz' _ _ 20 (by omega), hz' _ _ 3 (by omega),
      hz' _ _ 12 (by omega)] at e
    norm_num [hsq,show z^3 = -z by rw [pow_succ,hsq]; ring] at e
    apply hn'
    linear_combination (-3+z)*e + z^a*hsq

end GaussVanishing
