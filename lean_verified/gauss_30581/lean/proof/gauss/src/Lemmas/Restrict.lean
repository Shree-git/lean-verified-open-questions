import Lemmas.SimplePrime
import Lemmas.Progressions

namespace GaussVanishing
open Finset

-- Average the coprime exponents 1+i*m at modulus p*m, where p divides m.
theorem restrict_fibre (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (p m P : ℕ)
    (hp : 0 < p) (hm : 0 < m) (hd : p ∣ m) (hP : 0 < P)
    (hc : Nat.Coprime (p*m) P) (hV : ∀ k ∈ s, V k ^ P = 1)
    (hz : ∑ k ∈ s, V k * root (p*m) ^ f k = 0) :
    (∑ k ∈ s with (p : ℤ) ∣ f k, V k * root (p*m) ^ f k) = 0 := by
  have hv (i : ℕ) : ∑ k ∈ s, V k * root (p*m) ^ f k * root p ^ ((i : ℤ)*f k) = 0 := by
    have h : Nat.Coprime (1+i*m) m := by
      rw [Nat.mul_comm i m, Nat.coprime_add_mul_left_left]
      simp
    have hii := (h.of_dvd_right hd).mul_right h
    have he := freq_zero s f V (p*m) P (1+i*m) (Nat.mul_pos hp hm) hP hc hii hV hz
    unfold freq at he
    rw [← he]
    apply sum_congr rfl
    intro k _
    rw [root_nat_mul, pow_add, pow_one, Nat.mul_comm i m, pow_mul, scale_down p m hm,
      mul_assoc]
  have he := sum_eq_zero (s := range p) (fun i _ => hv i)
  rw [sum_comm] at he
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne')
  rw [mul_zero, ← he, sum_filter, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, orth p hp]
  split <;> simp [mul_comm]

theorem restrict_zero (θ : ℂ) (u b : ℤ) (p m P : ℕ) (a : ℤ) (L : ℕ)
    (hp : p.Prime) (hu : ¬(p : ℤ) ∣ u) (hb : (p : ℤ) ∣ b)
    (hm : 0 < m) (hd : p ∣ m) (hP : 0 < P)
    (hc : Nat.Coprime (p*m) P) (hθ : θ^P = 1)
    (hz : twistedSum θ u b (p*m) a L = 0) :
    (∑ k ∈ interval a L with (p : ℤ) ∣ k,
      θ ^ k * root (p*m) ^ quad u b k) = 0 := by
  rw [twisted_eq] at hz
  have hf (k : ℤ) : (p : ℤ) ∣ quad u b k ↔ (p : ℤ) ∣ k := by
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    unfold quad
    rw [dvd_add_left (dvd_mul_of_dvd_left hb k)]
    exact ⟨fun h => hpp.dvd_of_dvd_pow ((hpp.dvd_or_dvd h).resolve_left hu),
      fun h => dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _⟩
  have h := restrict_fibre (interval a L) (quad u b) (fun k => θ ^ k) p m P
    hp.pos hm hd hP hc (fun k _ => twist_power θ P hθ k) hz
  simp only [hf] at h
  exact h

theorem restrict_child (θ : ℂ) (u b : ℤ) (p m P : ℕ) (a : ℤ) (L : ℕ)
    (hp : p.Prime) (hu : ¬(p : ℤ) ∣ u)
    (hm : 0 < m) (hP : 0 < P)
    (hc : Nat.Coprime (p*(p*m)) P) (hθ : θ^P = 1)
    (hz : twistedSum θ u (p*b) (p*(p*m)) a L = 0) :
    ∃ A : ℤ, ∃ l : ℕ, a ≤ p*A ∧ p*A < a+p ∧
      a+L ≤ p*(A+l) ∧ p*(A+l) < a+L+p ∧ twistedSum (θ^p) u b m A l = 0 := by
  have h := restrict_zero θ u (p*b) p (p*m) P a L hp hu (dvd_mul_right _ _)
    (Nat.mul_pos hp.pos hm) (dvd_mul_right _ _) hP hc hθ hz
  obtain ⟨A,l,h₁,h₂,h₃,h₄,he⟩ := progression
    (fun k => θ^k * root (p*(p*m)) ^ quad u (p*b) k) a 0 L p hp.pos
  simp only [zero_add, sub_zero] at h₁ h₂ h₃ h₄ he
  refine ⟨A,l,h₁,h₂,h₃,h₄,?_⟩
  rw [twisted_eq, ← h, he]
  apply sum_congr rfl
  intro k _
  have hpow : θ ^ ((p : ℤ)*k) = (θ^p)^k := by
    cases k with
    | ofNat k => rw [Int.ofNat_eq_natCast, ← Int.natCast_mul, zpow_natCast, zpow_natCast, pow_mul]
    | negSucc k =>
      rw [Int.negSucc_eq, mul_neg, zpow_neg, zpow_neg, ← Nat.cast_succ, ← Int.natCast_mul,
        zpow_natCast, zpow_natCast, pow_mul]
  rw [hpow]
  congr 1
  have hq : quad u (p*b) (p*k) = (p : ℤ) * (p * quad u b k) := by unfold quad; ring
  rw [hq, root_nat_mul, root_nat_mul, Nat.mul_comm p (p*m),
    scale_down (p*m) p hp.pos, Nat.mul_comm p m, scale_down m p hp.pos]

end GaussVanishing
