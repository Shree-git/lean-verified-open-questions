import Lemmas.RatioCalc

namespace GaussVanishing
open Real

noncomputable def chord (N : ℕ) (t : ℤ) := ‖1-root N ^ t‖
noncomputable def ratio (N : ℕ) (z t : ℤ) := chord N (z*t) / chord N t

theorem chord_congr {N : ℕ} (hn : 0 < N) {x y : ℤ} (h : (N : ℤ) ∣ x-y) :
    chord N x = chord N y := by unfold chord; rw [(root_eq N hn _ _).mpr h]

theorem chord_neg (N : ℕ) (x : ℤ) : chord N (-x) = chord N x := by
  unfold chord
  rw [root_sine,root_sine,Int.cast_neg,neg_mul,sin_neg,abs_neg]

theorem chord_ne {N : ℕ} (hn : 0 < N) {x : ℤ} (hx : ¬(N : ℤ) ∣ x) :
    chord N x ≠ 0 := by
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (mt
    ((root_primitive N hn).zpow_eq_one_iff_dvd x).mp hx)))

theorem chord_fold (N : ℕ) (x : ℤ) (hn : 4 ≤ N)
    (hx : ¬(N : ℤ) ∣ x) (h₁ : ¬(N : ℤ) ∣ x-1) (h₂ : ¬(N : ℤ) ∣ x+1) :
    ∃ y : ℤ, 2 ≤ y ∧ 2*y ≤ N ∧ ∀ k : ℤ, chord N (x*k) = chord N (y*k) := by
  let t := x%N
  have h : (N : ℤ) ∣ x-t := ⟨x/N,by unfold t; linarith [Int.emod_add_mul_ediv x N]⟩
  have h0 : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht : t < N := Int.emod_lt_of_pos _ (by omega)
  have h3 : t ≠ 0 := by intro e; rw [e,sub_zero] at h; contradiction
  have h4 : t ≠ 1 := by intro e; rw [e] at h; contradiction
  have h5 : t ≠ (N : ℤ)-1 := by
    intro e
    apply h₂
    rw [show x+1=x-t+N by omega]
    exact dvd_add h (dvd_refl _)
  by_cases he : 2*t ≤ N
  · refine ⟨t,by omega,he,fun k => chord_congr (by omega) ?_⟩
    rw [← sub_mul]; exact dvd_mul_of_dvd_left h _
  · refine ⟨N-t,by omega,by omega,fun k => ?_⟩
    rw [← chord_neg N (((N : ℤ)-t)*k)]
    apply chord_congr (by omega)
    rw [show x*k - -(((N : ℤ)-t)*k) = (x-t+N)*k by ring]
    exact dvd_mul_of_dvd_left (dvd_add h (dvd_refl _)) _

theorem ratio_max (N : ℕ) (z t : ℤ) (hn : 4 ≤ N)
    (hz : ¬(N : ℤ) ∣ z) (hz1 : ¬(N : ℤ) ∣ z-1) (hz2 : ¬(N : ℤ) ∣ z+1)
    (ht : Int.gcd t N = 1) (ht1 : ¬(N : ℤ) ∣ t-1) (ht2 : ¬(N : ℤ) ∣ t+1) :
    ratio N z t < ratio N z 1 := by
  have ht0 : ¬(N : ℤ) ∣ t := by
    intro h
    have e := Int.gcd_eq_gcd_ab t N
    rw [ht,Nat.cast_one] at e
    have hd : (N : ℤ) ∣ 1 := e.symm ▸ dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)
    have : N ∣ 1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp this
    omega
  obtain ⟨u,hu,hu',eu⟩ := chord_fold N z hn hz hz1 hz2
  obtain ⟨v,hv,hv',ev⟩ := chord_fold N t hn ht0 ht1 ht2
  unfold ratio
  rw [eu t,eu 1,mul_comm u t,ev u,mul_comm v u,show chord N t = chord N v by simpa using ev 1]
  unfold chord
  simp only [root_sine,Int.cast_mul,Int.cast_one,mul_one,one_mul,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have half (k : ℤ) (h : 2*k ≤ N) : (k:ℝ)*(π/N) ≤ π/2 := by
    have h' : 2*(k:ℝ) ≤ N := by exact_mod_cast h
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h' pi_pos.le]
  apply ratio_trig (u:ℝ) (π/N) ((v:ℝ)*(π/N)) (by exact_mod_cast hu) (by positivity)
    (half _ hu') _ (half _ hv')
  exact lt_mul_of_one_lt_left (by positivity) (by exact_mod_cast (by omega : 1 < v))

theorem ratio_le (N : ℕ) (z t : ℤ) (hn : 4 ≤ N)
    (ht : Int.gcd t N = 1) (ht0 : ¬(N : ℤ) ∣ t)
    (ht1 : ¬(N : ℤ) ∣ t-1) (ht2 : ¬(N : ℤ) ∣ t+1) :
    ratio N z t ≤ ratio N z 1 := by
  have hp : 0 < N := by omega
  have he (x : ℤ) (h : ¬(N : ℤ) ∣ x) (hz : (N : ℤ) ∣ z-1 ∨ (N : ℤ) ∣ z+1) :
      ratio N z x = 1 := by
    apply (div_eq_one_iff_eq (chord_ne hp h)).mpr
    rcases hz with h'|h'
    · apply chord_congr hp; rw [show z*x-x=(z-1)*x by ring]; exact dvd_mul_of_dvd_left h' _
    · rw [← chord_neg N x]
      apply chord_congr hp; rw [show z*x - -x=(z+1)*x by ring]; exact dvd_mul_of_dvd_left h' _
  by_cases h : (N : ℤ) ∣ z
  · have hh (x : ℤ) : ratio N z x = 0 := by
      unfold ratio chord
      rw [((root_primitive N hp).zpow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left h x)]
      simp
    rw [hh,hh]
  by_cases h' : (N : ℤ) ∣ z-1 ∨ (N : ℤ) ∣ z+1
  · rw [he t ht0 h',he 1 (by exact_mod_cast (by simp; omega : ¬ N ∣ 1)) h']
  exact (ratio_max N z t hn h (not_or.mp h').1 (not_or.mp h').2 ht ht1 ht2).le

end GaussVanishing
