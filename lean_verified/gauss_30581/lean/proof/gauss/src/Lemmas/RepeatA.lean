import Lemmas.PeriodA

namespace GaussVanishing
open Finset

noncomputable def phase (θ : ℂ) (u b : ℤ) (m : ℕ) (k : ℤ) :=
  θ^k * root m ^ quad u b k

theorem phase_power (θ : ℂ) (P m : ℕ) (u b : ℤ) (hm : 0 < m) (hθ : θ^P = 1)
    (k : ℤ) : (phase θ u b m k)^(P*m) = 1 := by
  unfold phase
  rw [mul_pow, pow_mul, twist_power θ P hθ, one_pow, one_mul, Nat.mul_comm P m,
    pow_mul, root_period m hm, one_pow]

theorem phase_nonzero (θ : ℂ) (m : ℕ) (u b : ℤ) (hm : 0 < m) (hθ : θ ≠ 0)
    (k : ℤ) : phase θ u b m k ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hθ) (zpow_ne_zero _ ((root_primitive m hm).isUnit hm.ne').ne_zero)

theorem pair_mod_prime (u b : ℤ) (p h : ℕ) (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ u) (hb : (p : ℤ) ∣ b) (hd : p ∣ h)
    (x k : ℤ) (he : (h : ℤ) ∣ quad u b k - quad u b x) :
    (p : ℤ) ∣ k-x ∨ (p : ℤ) ∣ k+x := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  have h₁ : (p : ℤ) ∣ h := by exact_mod_cast hd
  rw [quad_diff] at he
  rcases hpp.dvd_or_dvd (h₁.trans he) with ha|ha
  · exact .inl ha
  · exact .inr ((hpp.dvd_or_dvd ((dvd_add_left hb).mp ha)).resolve_left hu)

theorem phase_fibre_zero (s m n h P : ℕ) (u b : ℤ) (θ : ℂ) (a : ℤ) (L : ℕ)
    (hn : Odd n) (hm : m = 2^s*n) (hm' : 0 < m) (hu : Int.gcd u m = 1)
    (hp : 3 ≤ P) (ht : IsPrimitiveRoot θ P) (hc : Nat.Coprime P (h*m))
    (hd : P*(h*period s m b) ∣ L) (x : ℤ) :
    fibre (interval a L) (quad u b) (phase θ u b m) h x = 0 := by
  have hd' := Nat.mul_dvd_mul_left h (period_dvd s m b n hm)
  have hz := ht.pow_of_coprime _ (hc.of_dvd_right hd').symm
  refine fibre_block a L _ _ h _ P _ hz.pow_eq_one (hz.ne_one (by omega)) ?_ ?_ hd x
  · intro k
    exact phase_shift θ u b m _ hm' (ht.isUnit (by omega)).ne_zero k
      (period_quad_mul s m n h u b hn hm hu k)
  · intro k
    exact quad_dvd _ _ _ _ _ (by simp)

theorem repeatA (s m n p j P : ℕ) (u b : ℤ) (θ : ℂ) (a A : ℤ) (L l : ℕ)
    (hn : Odd n) (hm : m = 2^s*n) (hm' : 0 < m) (hu : Int.gcd u m = 1)
    (hp : p.Prime) (ho : Odd p) (hj : 0 < j) (hpm : Nat.Coprime p m)
    (hu' : ¬(p : ℤ) ∣ u) (hb : (p : ℤ) ∣ b)
    (hP : 3 ≤ P) (ht : IsPrimitiveRoot θ P) (hc : Nat.Coprime P (p^(j+1)*m))
    (ha : a ≤ p*A) (ha' : p*A < a+p) (hb₁ : a+L ≤ p*(A+l)) (hb₂ : p*(A+l) < a+L+p)
    (hd : P*(p^j*period s m b) ∣ p*l)
    (hz : twistedSum θ u b (p^(j+1)*m) a L = 0) :
    L = p*l ∧ ∀ x : ℤ, fibre (interval a L) (quad u b) (phase θ u b m) (p^(j+1)) x = 0 := by
  have hp' := hp.odd_iff.mp ho
  have hpP := (Nat.coprime_mul_iff_right.mp hc).1
  have hcp := (Nat.coprime_pow_right_iff (Nat.succ_pos j) P p).mp hpP
  have hc' : Nat.Coprime P (p^j*m) :=
    (hcp.pow_right _).mul_right (Nat.coprime_mul_iff_right.mp hc).2
  have hP' : 0 < P := by omega
  have ht' := (ht.isUnit hP'.ne').ne_zero
  have hmP := Nat.mul_pos hP' hm'
  rw [twisted_eq] at hz
  have hsz := split_zero (interval a L) (quad u b) (fun k => θ^k) (p^(j+1)) m P
    (pow_pos hp.pos _) hm' hP' (hpm.pow_left _) hc.symm
    (fun k _ => twist_power θ P ht.pow_eq_one k) hz
  have hV := phase_power θ P m u b hm' ht.pow_eq_one
  have hli := split_lifts (interval a L) (quad u b) (phase θ u b m) p j (P*m)
    hp hmP (hcp.symm.mul_right hpm) (fun k _ => hV k) hsz
  have hal := phase_fibre_zero s m n (p^j) P u b θ a (p*l) hn hm hm' hu hP ht hc' hd
  have heq : L = p*l := by
    refine align_length a A L l p (p^j) (P*m) hp' ho ha ha' hb₁ hb₂ hmP
      (quad u b) (phase θ u b m) hV (phase_nonzero θ m u b hm' ht')
      (adjacent_nonzero θ (quad u b) m P hm' hP (Nat.coprime_mul_iff_right.mp hc).2 ht)
      (pair_mod_prime u b p _ hp hu' hb (dvd_pow_self _ hj.ne')) ?_ hal
    simpa only [pow_succ] using hli
  refine ⟨heq, fun x => ?_⟩
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [mul_zero, ← hli, heq, hal]

end GaussVanishing
