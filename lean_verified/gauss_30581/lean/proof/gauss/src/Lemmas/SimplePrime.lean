import Lemmas.SplitCRT

namespace GaussVanishing
open Finset

theorem missing_quad (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (u b : ℤ)
    (hu : ¬(p : ℤ) ∣ u) :
    ∃ y : ℤ, ∀ k : ℤ, ¬(p : ℤ) ∣ quad u b k - y := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hc
  have hu' : (u : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 u p).mp (by simpa using h.symm)
    exact hu (by simpa using hh)
  have ht : (2 : ZMod p) ≠ 0 := by
    have h := (ZMod.isUnit_iff_coprime 2 p).mpr
      (hp.coprime_iff_not_dvd.mpr (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    simpa using h.ne_zero
  have h4 : (4 : ZMod p) * u ≠ 0 := by
    rw [show (4 : ZMod p) = 2*2 by norm_num]
    exact mul_ne_zero (mul_ne_zero ht ht) hu'
  let y := (a - (b : ZMod p)^2) / (4 * (u : ZMod p))
  refine ⟨(y.val : ℤ), fun k hk => ?_⟩
  have hy : y = (u : ZMod p) * k^2 + b*k := by
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hk
    simpa [quad] using hh
  have hh : a - (b : ZMod p)^2 = ((u : ZMod p) * k^2 + b*k) * (4*u) :=
    (div_eq_iff h4).mp hy
  apply ha
  refine ⟨2*(u : ZMod p)*k+b, ?_⟩
  linear_combination hh

theorem simple_units (s : Finset ℤ) (V : ℤ → ℂ) (u b : ℤ) (p m : ℕ)
    (hp : p.Prime) (ho : p ≠ 2) (hu : ¬(p : ℤ) ∣ u)
    (hm : 0 < m) (hc : Nat.Coprime p m) (hV : ∀ k ∈ s, V k ^ m = 1)
    (hz : ∑ k ∈ s, V k * root p ^ quad u b k = 0) :
    ∀ x : ℤ, fibre s (quad u b) V p x = 0 := by
  obtain ⟨y,hy⟩ := missing_quad p hp ho u b hu
  intro x
  have hl := lift_eq s (quad u b) V p 0 m hp hm hc hV
    (by simpa using hz) x y (by simp)
  simp only [zero_add, pow_one] at hl
  rw [hl]
  simp [fibre, hy]

theorem twist_power (θ : ℂ) (P : ℕ) (h : θ ^ P = 1) (k : ℤ) :
    (θ ^ k)^P = 1 := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, ← pow_mul, Nat.mul_comm k P,
      pow_mul, h, one_pow]
  | negSucc k => rw [zpow_negSucc, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow, inv_one]

theorem delete_simple (θ : ℂ) (u b : ℤ) (p m P : ℕ) (a : ℤ) (L : ℕ)
    (hp : p.Prime) (ho : p ≠ 2) (hu : ¬(p : ℤ) ∣ u)
    (hm : 0 < m) (hP : 0 < P) (hc : Nat.Coprime p m) (hPW : Nat.Coprime (p*m) P)
    (hθ : θ^P = 1) (hz : twistedSum θ u b (p*m) a L = 0) :
    twistedSum θ u b m a L = 0 := by
  rw [twisted_eq] at hz ⊢
  have h := split_zero (interval a L) (quad u b) (fun k => θ ^ k) p m P hp.pos hm hP
    hc hPW (fun k _ => twist_power θ P hθ k) hz
  apply all_fibres_zero _ (quad u b) _ p hp.pos
  have hpc := (Nat.coprime_mul_iff_left.mp hPW).1
  refine simple_units _ _ _ _ p (P*m) hp ho hu (Nat.mul_pos hP hm) (hpc.mul_right hc) ?_ h
  intro k _
  rw [mul_pow, pow_mul, twist_power θ P hθ, one_pow, one_mul, Nat.mul_comm P m,
    pow_mul, root_period m hm, one_pow]

end GaussVanishing
