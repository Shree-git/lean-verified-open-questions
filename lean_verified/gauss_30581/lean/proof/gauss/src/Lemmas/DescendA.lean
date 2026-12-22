import Lemmas.TranslateA

namespace GaussVanishing

theorem descendA (s n m p j P : ℕ) (u b : ℤ) (θ : ℂ) (a : ℤ) (L : ℕ)
    (hn : Odd n) (hm : m = 2^s*n)
    (hp : p.Prime) (ho : Odd p) (hpm : Nat.Coprime p m)
    (hu : Int.gcd u ((p^(j+1)*m : ℕ) : ℤ) = 1)
    (hP : 3 ≤ P) (ht : IsPrimitiveRoot θ P) (hc : Nat.Coprime P (p^(j+1)*m))
    (hz : twistedSum θ u b (p^(j+1)*m) a L = 0)
    (hi : ∀ W < p^(j+1)*m, AHit W) :
    P*(p^j*period s m b) ∣ L ∧
      ∃ a' b' : ℤ, ((p^(j+1) : ℕ) : ℤ) ∣ b' ∧
      ∀ x : ℤ, fibre (interval a' L) (quad u b') (phase θ u b' m) (p^(j+1)) x = 0 := by
  have hn' : 0 < n := by obtain ⟨r,hr⟩ := hn; omega
  have hm' : 0 < m := by rw [hm]; positivity
  have hp' := hp.odd_iff.mp ho
  have hw := Nat.mul_pos (pow_pos hp.pos (j+1)) hm'
  have hu' := gcd_restrict hu (dvd_mul_right _ _)
  have hum := gcd_restrict hu (dvd_mul_left _ _)
  have hup := unit_not_dvd hu' hp (dvd_pow_self _ (Nat.succ_ne_zero _))
  obtain ⟨t,hb⟩ := choose_shift (p^(j+1)) u b ho.pow hu'
  have he : Even (b-(b+2*u*t)) := ⟨-u*t, by ring⟩
  rw [period_parity s m _ _ he]
  have hs := shift_zero θ u b _ a t L hw (ht.isUnit (by omega)).ne_zero hz
  generalize b + 2*u*t = B at hs hb ⊢
  refine And.intro ?_ ?_ <;> [skip; refine ⟨a-t,B,hb,?_⟩] <;> revert hs <;> intro hs
  all_goals
    cases j with
    | zero =>
      simp only [zero_add,pow_one,pow_zero,one_mul] at hs hc hi ⊢
      have hP' : 0 < P := by omega
      have hlt : m < p*m := by nlinarith
      have hpc := (Nat.coprime_mul_iff_right.mp hc)
      first
      | exact hi m hlt s n hn hm u B hum θ P ht hP hpc.2 (a-t) L
          (delete_simple θ u B p m P (a-t) L hp (by omega) hup hm' hP' hpm hc.symm ht.pow_eq_one hs)
      | rw [twisted_eq] at hs
        have hsz := split_zero (interval (a-t) L) (quad u B) (fun k => θ^k) p m P hp.pos
          hm' hP' hpm hc.symm (fun k _ => twist_power θ P ht.pow_eq_one k) hs
        exact simple_units _ _ u B p (P*m) hp (by omega) hup (Nat.mul_pos hP' hm')
          (hpc.1.symm.mul_right hpm) (fun k _ => phase_power θ P m u B hm' ht.pow_eq_one k) hsz
    | succ j =>
      have hpb : (p : ℤ) ∣ B := (show (p : ℤ) ∣ ((p^(j+2) : ℕ) : ℤ) by
        exact_mod_cast dvd_pow_self p (by omega : j+2 ≠ 0)).trans hb
      have hlt : p^j*m < p^(j+2)*m := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right hp.one_lt (by omega)) hm'
      obtain ⟨A,l,h₁,h₂,h₃,h₄,hd⟩ := child_length s n m p j P u B θ (a-t) L hn hm hm'
        hp ho hpb hu hP ht hc hs (hi _ hlt)
      have hr := repeatA s m n p (j+1) P u B θ (a-t) A L l hn hm hm' hum hp ho
        (by omega) hpm hup hpb hP ht hc h₁ h₂ h₃ h₄ hd hs
      first | exact hr.2 | rw [hr.1]; exact hd

end GaussVanishing
