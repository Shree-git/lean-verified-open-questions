import Lemmas.TranslateA

namespace GaussVanishing

theorem even_A (j : ℕ) (u b : ℤ) (hu : Int.gcd u ((2^(j+2) : ℕ) : ℤ) = 1)
    (θ : ℂ) (P : ℕ) (ht : IsPrimitiveRoot θ P) (hP : 3 ≤ P)
    (hc : Nat.Coprime P (2^(j+2))) (a : ℤ) (L : ℕ)
    (hz : twistedSum θ u (2*b) (2^(j+2)) a L = 0) (hi : AHit (2^j)) :
    P * period (j+2) (2^(j+2)) (2*b) ∣ L := by
  have he : Even (2*b) := ⟨b, by ring⟩
  simp only [period,show 2 ≤ j+2 by omega,he,and_self,or_true,if_true]
  have hu' := odd_of_gcd u _ hu (dvd_pow_self 2 (by omega : j+2 ≠ 0))
  have hs := shift_zero θ u (2*b) _ a 1 L (by positivity) (ht.isUnit (by omega)).ne_zero hz
  rw [show 2*b+2*u*1 = 2*(b+u) by ring] at hs
  have eq : 2^(j+2) = 2*(2*(2^j)) := by ring
  rw [eq] at hu hz hs hc ⊢
  have hd : 2^j ∣ 2*(2*(2^j)) := (dvd_mul_left _ 2).trans (dvd_mul_left _ 2)
  have child (B A : ℤ) (h : twistedSum θ u (2*B) (2*(2*(2^j))) A L = 0) :
      ∃ l : ℕ, ∃ t : ℤ, A ≤ 2*t ∧ 2*t < A+2 ∧ A+L ≤ 2*(t+l) ∧ 2*(t+l) < A+L+2 ∧
      P*period j (2^j) B ∣ l := by
    obtain ⟨t,l,h₁,h₂,h₃,h₄,hz'⟩ := restrict_child θ u B 2 (2^j) P A L Nat.prime_two
      (unit_not_dvd hu Nat.prime_two (dvd_mul_right _ _)) (by positivity) (by omega)
      hc.symm ht.pow_eq_one h
    refine ⟨l,t,by simpa using h₁,by simpa using h₂,by simpa using h₃,by simpa using h₄,?_⟩
    exact hi j 1 odd_one (by simp) u B (gcd_restrict hu hd) _ P
      (ht.pow_of_coprime 2 (hc.of_dvd_right (dvd_mul_right _ _)).symm)
      hP (hc.of_dvd_right hd) t l hz'
  obtain ⟨l,t,h₁,h₂,h₃,h₄,hl⟩ := child b a hz
  obtain ⟨r,v,k₁,k₂,k₃,k₄,hr⟩ := child (b+u) (a-1) hs
  have hl' := (dvd_mul_right P _).trans hl
  have hr' := (dvd_mul_right P _).trans hr
  have e : r = l := by
    have h := Nat.dvd_sub hr' hl'
    have h' := Nat.dvd_sub hl' hr'
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have := Nat.le_of_dvd (by omega : 0 < l-r) h'; omega
    · have := Nat.le_of_dvd (by omega : 0 < r-l) h; omega
  subst r
  have hfull : P*2^j ∣ l := by
    unfold period at hl hr
    split at hl
    · split at hr
      · obtain ⟨d,hd⟩ := hu'
        rename_i h h'
        simp only [Int.odd_iff,Int.even_iff] at h h'
        omega
      · exact hr
    · exact hl
  rw [show L = 2*l by omega,Nat.mul_div_cancel_left _ (by decide : 0 < 2),mul_left_comm]
  exact Nat.mul_dvd_mul_left _ hfull

end GaussVanishing
