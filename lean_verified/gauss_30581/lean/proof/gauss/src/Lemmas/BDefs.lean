import Lemmas.BEnd0

/-! Assertion B: the hypothesis predicate at a modulus, the necessity statement used
as induction hypothesis, and their transfer to divisors. -/

open Finset

noncomputable section

namespace GaussVanishing

def BHyp (W : ℕ) (u b : ℤ) : Prop :=
  ∃ s n : ℕ, Odd n ∧ W = 2^s * n ∧
    ((2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨ (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))

def BNec (W : ℕ) : Prop :=
  ∀ (u b d a : ℤ) (L : ℕ), BHyp W u b → Odd d →
    (W : ℤ) ∣ u*d + b - ((W/2 : ℕ) : ℤ) → twistedSum 1 u b W a L = 0 →
    (W : ℤ) ∣ (L : ℤ) ∨ (W : ℤ) ∣ dcentre a L - d

theorem b_hyp_odd {W : ℕ} {u b : ℤ} (h : BHyp W u b) : Odd b := by
  obtain ⟨s, n, -, -, h | h⟩ := h
  · exact h.2.2
  · exact h.2.2.2

theorem b_hyp_even {W : ℕ} {u b : ℤ} (h : BHyp W u b) : ∃ T : ℕ, 0 < T ∧ W = 2*T := by
  obtain ⟨s, n, hn, hW, h⟩ := h
  have hs : 1 ≤ s := by rcases h with h | h <;> omega
  have hn0 : 0 < n := hn.pos
  refine ⟨2^(s-1) * n, by positivity, ?_⟩
  rw [hW, ← mul_assoc, ← pow_succ']
  congr 2; omega

theorem b_hyp_unit {W : ℕ} {u b : ℤ} (h : BHyp W u b) (p : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hpW : p ∣ W) : ¬ (p : ℤ) ∣ u := by
  obtain ⟨s, n, hn, hW, h⟩ := h
  have hpn : p ∣ n := by
    rw [hW] at hpW
    rcases (Nat.Prime.dvd_mul hp).mp hpW with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)) ho
    · exact h1
  intro hu
  have key : ∀ M : ℕ, p ∣ M → Int.gcd u M = 1 → False := by
    intro M hM hg
    have : (p : ℤ) ∣ (Int.gcd u M : ℤ) := Int.dvd_coe_gcd hu (Int.natCast_dvd_natCast.mpr hM)
    rw [hg] at this
    have := Int.eq_one_of_dvd_one (by positivity) this
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this
  rcases h with h | h
  · exact key W hpW h.2.1
  · exact key n hpn h.2.1

theorem b_gcd_dvd (u : ℤ) (M N : ℕ) (hd : N ∣ M) (h : Int.gcd u M = 1) : Int.gcd u N = 1 := by
  have h' : Nat.Coprime u.natAbs M := by
    unfold Nat.Coprime; unfold Int.gcd at h; simpa using h
  have := Nat.Coprime.coprime_dvd_right hd h'
  unfold Int.gcd; unfold Nat.Coprime at this; simpa using this

theorem b_hyp_div {W W' : ℕ} {u b : ℤ} (h : BHyp W u b) (p : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hW : W = p * W') : BHyp W' u b := by
  obtain ⟨s, n, hn, hWn, h⟩ := h
  have hpn : p ∣ n := by
    have hpW : p ∣ 2^s * n := hWn ▸ hW ▸ dvd_mul_right p W'
    rcases (Nat.Prime.dvd_mul hp).mp hpW with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)) ho
    · exact h1
  obtain ⟨n', rfl⟩ := hpn
  have hW' : W' = 2^s * n' := by
    have : p * W' = p * (2^s * n') := by rw [← hW, hWn]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  refine ⟨s, n', (Nat.odd_mul.mp hn).2, hW', ?_⟩
  rcases h with h | h
  · exact Or.inl ⟨h.1, b_gcd_dvd u W W' ⟨p, by rw [hW]; ring⟩ h.2.1, h.2.2⟩
  · exact Or.inr ⟨h.1, b_gcd_dvd u (p*n') n' ⟨p, by ring⟩ h.2.1, h.2.2⟩

theorem b_hyp_lin {W : ℕ} {u b : ℤ} (h : BHyp W u b) (b' : ℤ) (hb : Odd b') : BHyp W u b' := by
  obtain ⟨s, n, hn, hW, h | h⟩ := h
  · exact ⟨s, n, hn, hW, Or.inl ⟨h.1, h.2.1, hb⟩⟩
  · exact ⟨s, n, hn, hW, Or.inr ⟨h.1, h.2.1, h.2.2.1, hb⟩⟩

/-- Either `u` is even or `4 ∣ W`. -/
theorem b_hyp_par {W : ℕ} {u b : ℤ} (h : BHyp W u b) : Even u ∨ 4 ∣ W := by
  obtain ⟨s, n, hn, hW, h | h⟩ := h
  · right; rw [hW]
    exact Dvd.dvd.mul_right (by
      rw [show (4 : ℕ) = 2^2 by norm_num]; exact Nat.pow_dvd_pow 2 h.1) _
  · exact Or.inl h.2.2.1

end GaussVanishing
