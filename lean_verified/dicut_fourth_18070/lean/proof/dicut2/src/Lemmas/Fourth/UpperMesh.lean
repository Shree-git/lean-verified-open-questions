import Lemmas.Fourth.Defs

namespace TournamentPartition.FourthUpper

noncomputable def drift (c y : ℝ) : ℝ := 4*y^3/(c+2*y)

private theorem cross (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn F (Set.Icc a b)) (gap : F a + 1 ≤ F b ∨ F b + 1 ≤ F a) :
    ∃ x ∈ Set.Icc a b, ∃ j : ℤ, F x = j := by
  rcases gap with h | h
  · obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hf
      (show (↑⌈F a⌉ : ℝ) ∈ Set.Icc (F a) (F b) from
        ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans h⟩)
    exact ⟨x,hx,_,he⟩
  · obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hf
      (show (↑⌈F b⌉ : ℝ) ∈ Set.Icc (F b) (F a) from
        ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans h⟩)
    exact ⟨x,hx,_,he⟩

theorem mesh (a b : ℝ) {c q L : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hl : 0 < L) (hlc : 4*L ≤ c) (he : q*L^3 = c) :
    ∃ x ∈ Set.Icc 0 (2*L), ∃ j : ℤ, q*(a+b*x-drift c x) = j := by
  let F := fun y => q*(a+b*y-drift c y)
  have cont : ContinuousOn F (Set.Icc 0 (2*L)) := by
    unfold F drift
    refine continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id' _))).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))
    intro x hx
    exact ne_of_gt (by linarith [hx.1])
  have h1 : q * drift c L ≤ 4 := by
    unfold drift
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h2 : 16 ≤ q * drift c (2*L) := by
    unfold drift
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have gap : F 0 + 1 ≤ F L ∨ F L + 1 ≤ F (2*L) ∨ F (2*L)+1 ≤ F L := by
    have hz : drift c 0 = 0 := by simp [drift]
    unfold F
    rw [hz]
    by_contra! hn
    linarith
  rcases gap with h | h
  · have hi : Set.Icc 0 L ⊆ Set.Icc 0 (2*L) := Set.Icc_subset_Icc le_rfl (by linarith)
    obtain ⟨x,hx,hj⟩ := cross F hl.le (cont.mono hi) (.inl h)
    exact ⟨x,hi hx,hj⟩
  · have hi : Set.Icc L (2*L) ⊆ Set.Icc 0 (2*L) := Set.Icc_subset_Icc hl.le le_rfl
    obtain ⟨x,hx,hj⟩ := cross F (by linarith : L ≤ 2*L) (cont.mono hi) h
    exact ⟨x,hi hx,hj⟩

theorem drift_bound {x y c L q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3*L)
    (hd : y-x ≤ q) (hc : 0 < c) :
    |drift c y - drift c x| ≤ 108*q*L^2/c := by
  have hy0 := hx.trans hxy
  have hl : 0 ≤ L := by linarith
  have hm : drift c x ≤ drift c y := by
    unfold drift
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pow_le_pow_left₀ hx hxy 3
    have h2 := pow_le_pow_left₀ hx hxy 2
    linarith [mul_le_mul_of_nonneg_left h3 hc.le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hx hy0)]
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  have hsum : y^2+y*x+x^2 ≤ 27*L^2 := by
    have hxl := hxy.trans hy
    linarith [pow_le_pow_left₀ hx hxl 2, pow_le_pow_left₀ hy0 hy 2,
      mul_le_mul hy hxl hx (by positivity)]
  calc
    _ ≤ 4*y^3/(c+2*y) - 4*x^3/(c+2*y) := by
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by linarith : c+2*x ≤ c+2*y)) _
    _ = 4*(y-x)*(y^2+y*x+x^2)/(c+2*y) := by rw [← sub_div]; ring
    _ ≤ 108*q*L^2/c := by
      have hq : 0 ≤ q := by linarith
      apply div_le_div₀ (by positivity) _ hc (by linarith)
      linarith [mul_le_mul hd hsum (by positivity) hq]

theorem select_int (r : ℚ) (j : ℤ) (z : ℝ) :
    ∃ s t : ℤ, z ≤ s ∧ (s : ℝ) < z + r.den ∧ j + r.num*s = (r.den : ℤ)*t := by
  have hco : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using r.reduced
  obtain ⟨u,v,hu⟩ := hco
  let w : ℤ := -j*u
  let b : ℤ := ⌈(z-w)/r.den⌉
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have h1 : (z-w)/r.den ≤ (b : ℝ) := Int.le_ceil _
  have h2 : (b : ℝ) < (z-w)/r.den + 1 := Int.ceil_lt_add_one _
  refine ⟨w+r.den*b,j*v+r.num*b,?_,?_,?_⟩
  · push_cast
    linarith [(div_le_iff₀ hd).mp h1]
  · push_cast
    linarith [(lt_div_iff₀ hd).mp (show (b : ℝ)-1 < (z-w)/r.den by linarith)]
  · unfold w
    linear_combination -j * hu

end TournamentPartition.FourthUpper
