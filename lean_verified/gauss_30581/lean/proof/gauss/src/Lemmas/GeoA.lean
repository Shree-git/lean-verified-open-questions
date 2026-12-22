import Lemmas.DescendA

namespace GaussVanishing
open Finset ComplexConjugate

theorem neg_period (P : ℕ) (hp : 0 < P) (ho : Odd P) (z : ℂ)
    (hz : IsPrimitiveRoot z P) (n : ℕ) : (-z)^n = 1 ↔ 2*P ∣ n := by
  constructor
  · intro h
    have he : Even n := by
      rcases Nat.even_or_odd n with h'|h'
      · exact h'
      have hh := congrArg (fun t : ℂ => t^P) h
      rw [← pow_mul,mul_comm,pow_mul,ho.neg_pow,hz.pow_eq_one,h'.neg_pow,one_pow,one_pow] at hh
      norm_num at hh
    rw [he.neg_pow] at h
    exact (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd he.two_dvd
      (hz.dvd_of_pow_eq_one _ h)
  · rintro ⟨t,rfl⟩
    rw [mul_assoc, (show Even (2*(P*t)) from ⟨P*t, by ring⟩).neg_pow,mul_left_comm,pow_mul,
      hz.pow_eq_one,one_pow]

theorem geo_step (f : ℤ → ℂ) (z : ℂ) (h : ℕ) (hs : ∀ k, f (k+h) = z*f k)
    (x : ℤ) (n : ℕ) :
    (1-z)*(∑ i ∈ range n, f (x+(h : ℤ)*i)) = f x*(1-z^n) := by
  have e (i : ℕ) : f (x+(h : ℤ)*i) = f x*z^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,hs,ih,pow_succ]; ring
  simp_rw [e]
  rw [← mul_sum,mul_left_comm, mul_comm (1-z), geom_sum_mul_neg]

theorem geo_cancel (P : ℕ) (hp : 0 < P) (ho : Odd P) (z : ℂ) (hz : IsPrimitiveRoot z P)
    (A B : ℂ) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (l m : ℕ)
    (hl : 0 < l) (hl' : l ≤ P) (hm : m ≤ P)
    (he : A*(1-(-z)^l)+B*(1-(-z)^m) = 0) : A+B = 0 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.ne'
  have he' : A+B = A*(-z)^l+B*(-z)^m := by linear_combination he
  have hi := congrArg (fun t : ℂ => conj t) he'
  simp only [map_add,map_mul,map_pow,← Complex.inv_eq_conj ha,← Complex.inv_eq_conj hb,
    ← Complex.inv_eq_conj (show ‖-z‖ = 1 by simpa using hn),inv_pow] at hi
  have na : A ≠ 0 := by intro h; simp [h] at ha
  have nb : B ≠ 0 := by intro h; simp [h] at hb
  have nz := (hz.isUnit hp.ne').ne_zero
  have nx := pow_ne_zero l (neg_ne_zero.mpr nz)
  have ny := pow_ne_zero m (neg_ne_zero.mpr nz)
  generalize hx : (-z)^l = X at nx hi he'
  generalize hy : (-z)^m = Y at ny hi he'
  field_simp at hi
  by_cases h : X*Y = 1
  · have hd : 2*P ∣ l+m := by
      rw [← neg_period P hp ho z hz,pow_add,hx,hy]; assumption
    have := Nat.le_of_dvd (by omega : 0 < l+m) hd
    rw [show l=P by omega,show m=P by omega,ho.neg_pow,hz.pow_eq_one] at he
    linear_combination he/2
  · apply (mul_eq_zero.mp (show (A+B)*(X*Y-1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr h)
    linear_combination hi - he'

theorem geo_zero (f : ℤ → ℂ) (z : ℂ) (hs : ∀ k, f (k+(1 : ℕ)) = z*f k)
    (a : ℤ) (L : ℕ) (hn : f a ≠ 0) (hz : ∑ k ∈ interval a L, f k = 0) : z^L = 1 := by
  rw [interval_range] at hz
  have h := geo_step f z 1 hs a L
  simp only [Nat.cast_one,one_mul,hz,mul_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hn)).symm

theorem small_A (s : ℕ) (hs : s ≤ 1) (u b : ℤ) (hu : Int.gcd u ((2^s : ℕ) : ℤ) = 1)
    (θ : ℂ) (P : ℕ) (ht : IsPrimitiveRoot θ P) (hP : 3 ≤ P)
    (hc : Nat.Coprime P (2^s)) (a : ℤ) (L : ℕ)
    (hz : twistedSum θ u b (2^s) a L = 0) :
    P * period s (2^s) b ∣ L := by
  rw [twisted_eq] at hz
  have hn := (ht.isUnit (by omega)).ne_zero
  have hf := phase_nonzero θ (2^s) u b (by positivity) hn a
  by_cases h : period s (2^s) b = 1
  · rw [h,mul_one]
    apply ht.dvd_of_pow_eq_one
    refine geo_zero _ θ ?_ a L hf hz
    intro k
    have hd := period_quad s (2^s) 1 u b odd_one (by simp) hu k
    rw [h] at hd
    simpa only [phase,pow_one] using phase_shift θ u b (2^s) 1 (by positivity) hn k hd
  have e : s = 1 := by by_contra he; simp [period,show s=0 by omega] at h
  subst s
  have hb : Even b := Int.not_odd_iff_even.mp fun ho => h (by simp [period,ho])
  simp only [pow_one] at hu hc hf hz ⊢
  have ho := odd_of_gcd u 2 hu (dvd_refl _)
  rw [show period 1 2 b = 2 by simp [period,Int.not_odd_iff_even.mpr hb],mul_comm,
    ← neg_period P (by omega) (Nat.coprime_two_right.mp hc) θ ht]
  refine geo_zero _ _ ?_ a L hf hz
  intro k
  have eq : root 2 ^ quad u b (k+1) = root 2 ^ (quad u b k + 1) := by
    apply (root_eq 2 (by decide) _ _).mpr
    obtain ⟨r,hr⟩ := ho
    obtain ⟨v,hv⟩ := hb
    refine ⟨u*k+r+v,?_⟩
    norm_num [quad]; linear_combination hr + hv
  unfold phase
  rw [Nat.cast_one,eq,zpow_add₀ hn,zpow_one,
    zpow_add₀ ((root_primitive 2 (by decide)).isUnit (by decide)).ne_zero,zpow_one,
    (root_primitive 2 (by decide)).eq_neg_one_of_two_right]
  ring

end GaussVanishing
