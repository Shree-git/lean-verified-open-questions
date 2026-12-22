import Lemmas.Fourth.UpperMesh

namespace TournamentPartition.FourthUpper

theorem cubic (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1:ℝ)/3)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow (n := 3) hx (by decide)

theorem dirichlet (a u : ℝ) (hu : 1 ≤ u) :
    ∃ r : ℚ, (r.den : ℝ) ≤ u ∧ |a-(r:ℝ)| * r.den ≤ 1/u := by
  have hp : 0 < ⌊u⌋₊ := by exact Nat.floor_pos.mpr hu
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le a hp
  have hrp : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  refine ⟨r,(Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith)),?_⟩
  rw [← le_div_iff₀ hrp, div_div]
  have hu0 : 0 < u := by linarith
  exact hr.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hrp.le))

theorem length_bounds {c q u L : ℝ} (hc : 64 ≤ c) (hu : 1 ≤ u)
    (hu4 : u^4=c) (hq : 1 ≤ q) (hqu : q ≤ u)
    (hl : 0 < L) (he : q*L^3=c) :
    u ≤ L ∧ 6*L+1 ≤ c ∧ q*L^2 ≤ u^3 ∧ L^2 ≤ u^3 := by
  have hqp : 0 < q := by linarith
  have hup : 0 < u := by linarith
  have hul : u ≤ L := by
    apply (pow_le_pow_iff_left₀ hup.le hl.le (by decide : 3 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ hqp
    linarith [mul_le_mul_of_nonneg_right hqu (pow_nonneg hup.le 3)]
  have hu2 : 2 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 2) hup.le (by decide : 4 ≠ 0)).mp
    linarith
  have hq2 : q*L^2 ≤ u^3 := by
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_left hul (pow_nonneg hup.le 3)]
  refine ⟨hul,?_,hq2,?_⟩
  · have hl3 : L^3 ≤ c := by
      linarith [mul_le_mul_of_nonneg_right hq (pow_nonneg hl.le 3)]
    by_cases h : L ≤ 3
    · linarith
    · have hh : 9 ≤ L^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hh hl.le]
  · linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg L)]

private theorem phase_id {c s z y : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    (hz : z = (c-1)/2) (hs : y=s-z) :
    c^3/(2*(2*s+1))-1/2-2*s^2 =
      c^2/2-1/2-2*z^2+(-c-4*z)*y-drift c y := by
  have hd : 2*s+1=c+2*y := by linarith
  rw [hd, show s=z+y by linarith]
  unfold drift
  field_simp
  ring

theorem phase {c q u L : ℝ} (r : ℚ) (hq : q = r.den)
    (hc : 64 ≤ c) (hu : 1 ≤ u) (hu4 : u^4=c)
    (hqu : q ≤ u) (hl : 0 < L) (he : q*L^3=c)
    (ha : |(-c-4*((c-1)/2))-(r:ℝ)| * q ≤ 1/u) :
    ∃ s : ℕ, ∃ t : ℤ, (c-1)/2 ≤ (s:ℝ) ∧ (s:ℝ) ≤ (c-1)/2+3*L ∧
      |c^3/(2*(2*(s:ℝ)+1))-1/2-t| ≤ 109/u := by
  have hc0 : 0 < c := by linarith
  have hu0 : 0 < u := by linarith
  have hq1 : 1 ≤ q := by rw [hq]; exact_mod_cast r.den_pos
  have hq0 : 0 < q := by linarith
  obtain ⟨hul,hlc,hq2,_⟩ := length_bounds hc hu hu4 hq1 hqu hl he
  let z := (c-1)/2
  let a := c^2/2-1/2-2*z^2-(r:ℝ)*z
  let b := -c-4*z-(r:ℝ)
  obtain ⟨x,⟨hx,hx2⟩,j,hj⟩ := mesh a b hc0 hq0 hl (by linarith) he
  obtain ⟨s,t,hs,hs',hst⟩ := select_int r j (z+x)
  let y := (s:ℝ)-z
  have hxy : x ≤ y := by unfold y; linarith
  have hy : 0 ≤ y := hx.trans hxy
  have hd : y-x ≤ q := by unfold y; linarith
  have hy3 : y ≤ 3*L := by linarith
  have hz0 : 0 ≤ z := by unfold z; linarith
  have hs0 : 0 ≤ s := by exact_mod_cast (show (0:ℝ) ≤ s by linarith)
  refine ⟨s.toNat,t+2*s^2,?_,?_,?_⟩
  · rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hs0]
    exact le_trans (le_add_of_nonneg_right hx) hs
  · rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hs0]
    change (s:ℝ) ≤ z+3*L
    unfold y at hy3
    linarith
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hs0]
  push_cast
  have hrat : q*(r:ℝ) = r.num := by
    rw [Rat.cast_def, ← hq]
    field_simp
  have ht : a+b*x-drift c x+(r:ℝ)*s=t := by
    have hh : (j:ℝ)+(r.num:ℝ)*s=q*t := by rw [hq]; exact_mod_cast hst
    apply mul_left_cancel₀ hq0.ne'
    rw [mul_add, ← mul_assoc q (r:ℝ), hrat, hj, hh]
  have hid := phase_id (s := s) (z := z) hc0 hy rfl rfl
  have hid' : c^3/(2*(2*(s:ℝ)+1))-1/2-((t:ℝ)+2*s^2) =
      b*(y-x) - (drift c y-drift c x) := by
    unfold a b at ht
    unfold b
    have hzy : y = (s:ℝ)-z := rfl
    linear_combination hid + ht + (r:ℝ)*hzy
  rw [hid']
  have hb : |b| * q ≤ 1/u := ha
  have hd' : 108*q*L^2/c ≤ 108/u := by
    rw [div_le_div_iff₀ hc0 hu0]
    linarith [mul_le_mul_of_nonneg_right hq2 hu0.le]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hlin := (mul_le_mul_of_nonneg_left hd (abs_nonneg b)).trans hb
  have hdr := (drift_bound hx hxy hy3 hd hc0).trans hd'
  exact (add_le_add hlin hdr).trans (by rw [← add_div]; norm_num)

end TournamentPartition.FourthUpper
