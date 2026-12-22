import Lemmas.FibreA

namespace GaussVanishing

theorem odd_step (s n W : ℕ) (hn : Odd n) (hw : W = 2^s*n)
    (u b : ℤ) (hu : Int.gcd u W = 1) (θ : ℂ) (P : ℕ) (ht : IsPrimitiveRoot θ P)
    (hP : 3 ≤ P) (hc : Nat.Coprime P W) (a : ℤ) (L : ℕ)
    (hz : twistedSum θ u b W a L = 0) (hi : ∀ V < W, AHit V) (hn' : n ≠ 1) :
    P * period s W b ∣ L := by
  have step (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
      P * period s W b ∣ p*L ∧
      (P * period s W b ∣ L ∨ ∃ q, q.Prime ∧ q ∣ n ∧ Nat.Coprime p q) := by
    obtain ⟨e,r,hr,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (by intro h; rw [h] at hn; simp at hn : n ≠ 0) p hp.ne_one
    cases e with
    | zero => simp at eq; exact (hr (eq ▸ hd)).elim
    | succ j =>
      have odd (t : ℕ) (h : t ∣ n) : Odd t :=
        Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hn).of_dvd_left h)
      have op := odd p hd
      have or' := odd r (eq ▸ dvd_mul_left _ _)
      have cp := (Nat.coprime_two_right.mpr op).pow_right s |>.mul_right
        (hp.coprime_iff_not_dvd.mpr hr)
      have ew : W = p^(j+1)*(2^s*r) := by rw [hw,eq]; ring
      rw [ew] at hu hc hz hi ⊢
      obtain ⟨hd',hf⟩ := descendA s r _ p j P u b θ a L or' rfl hp op cp hu hP ht hc hz hi
      rw [period_mul s _ r _ b rfl]
      constructor
      · rw [pow_succ',mul_assoc, mul_left_comm P]
        exact Nat.mul_dvd_mul_left p hd'
      by_cases he : r = 1
      · left
        subst r
        rw [mul_one] at hd' hf hu hc ⊢
        obtain ⟨A,B,hb,hf⟩ := hf
        have hup := unit_not_dvd hu hp (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : j+1 ≠ 0)) _)
        have hd₀ : P*p^j ∣ L := (by rw [← mul_assoc] at hd'; exact (dvd_mul_right _ _).trans hd')
        have hd₁ := fibre_dvd s p j P hp op A L θ u B hup hb hP ht hc hd₀ hf
        obtain ⟨t,et⟩ := hd₀
        rw [et,← mul_assoc] at hd'
        rw [et,pow_succ,← mul_assoc] at hd₁
        have hpos : 0 < P*p^j := Nat.mul_pos (by omega) (pow_pos hp.pos _)
        have cc := (Nat.coprime_two_right.mpr op).pow_right s |>.of_dvd_right
          (period_dvd s (2^s) b 1 (by simp))
        rw [et,pow_succ,mul_assoc (p^j),← mul_assoc]
        exact Nat.mul_dvd_mul_left _ (cc.mul_dvd_of_dvd_of_dvd
          ((Nat.mul_dvd_mul_iff_left hpos).mp hd₁) ((Nat.mul_dvd_mul_iff_left hpos).mp hd'))
      · obtain ⟨q,hq,hqr⟩ := Nat.exists_prime_and_dvd he
        exact Or.inr ⟨q,hq,hqr.trans (eq ▸ dvd_mul_left _ _),
          (hp.coprime_iff_not_dvd.mpr hr).of_dvd_right hqr⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn'
  obtain ⟨h,h'|⟨q,hq,hqd,cp⟩⟩ := step p hp hd
  · exact h'
  have h' := Nat.dvd_gcd h (step q hq hqd).1
  rwa [Nat.gcd_mul_right,cp.gcd_eq_one,one_mul] at h'

end GaussVanishing
