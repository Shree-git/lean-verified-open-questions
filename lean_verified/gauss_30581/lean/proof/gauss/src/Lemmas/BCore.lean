import Lemmas.BAlt
import Lemmas.BOne
import Lemmas.BTwo

/-! Assertion B: strong induction on the modulus, splitting by the number of odd
prime factors. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_fib_gen (W p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hWm : W = p^e * m) (hc : Nat.Coprime p m) (u b d : ℤ) (hB : BHyp W u b) (hd : Odd d)
    (hdW : (W : ℤ) ∣ u*d + b - ((W/2 : ℕ) : ℤ))
    (IH : ∀ W', W' ∣ W → W' < W → BNec W') (a : ℤ) (L : ℕ)
    (hz : twistedSum 1 u b W a L = 0) :
    ∀ x : ℤ, fibre (interval a L) (quad u b) (phase 1 u b m) (p^e) x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
  exact b_fibres W p i m hp hp2 hWm hc u b d hB hd hdW IH a L hz

theorem b_cop_two (p s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Nat.Coprime p (2^s) :=
  Nat.Coprime.pow_right s ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)

theorem b_prime_odd (p n : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hn : Odd n) : p ≠ 2 := by
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpn)

theorem b_nec_step (W : ℕ) (IH : ∀ W' < W, BNec W') : BNec W := by
  intro u b d a L hB hd hdW hz
  have IH' : ∀ W', W' ∣ W → W' < W → BNec W' := fun W' _ h => IH W' h
  obtain ⟨s, n, hn, hW, hyp⟩ := id hB
  have hs : 1 ≤ s := by rcases hyp with h | h <;> omega
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  have hdvdW : ∀ q, q ∣ n → q ∣ W := fun q hq => hW ▸ Dvd.dvd.mul_left hq _
  by_cases hn1 : n = 1
  · subst hn1
    rw [mul_one] at hW
    subst hW
    refine powerB s u b ?_ d hdW a L hz
    rcases hyp with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2⟩
  -- first prime
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 := b_prime_odd p n hp hpn hn
  have hop : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨e, n₁, hpn₁, hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, pow_zero, one_mul] at hne; exact absurd (hne ▸ hpn) hpn₁
    · exact h
  obtain ⟨hWp, altp⟩ := b_alt W p hp hp2 (hdvdW p hpn) u b d hB hd hdW IH' a L hz
  obtain ⟨T, hT, hWT⟩ := b_hyp_even hB
  have hW2 : W / 2 = T := by rw [hWT]; omega
  by_cases hn₁1 : n₁ = 1
  · -- one odd prime
    rw [hn₁1, mul_one] at hne
    have hWm : W = p^e * 2^s := by rw [hW, hne]; ring
    have hcp := b_cop_two p s hp hp2
    rcases altp with hL | hδ
    · exact oneB s n W hn hW u b hyp d hd hdW p e hp hop he hne a L hz hL
        (b_fib_gen W p e (2^s) hp hp2 he hWm hcp u b d hB hd hdW IH' a L hz)
    · have hdT : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ) := by rw [← hWT, ← hW2]; exact hdW
      have hzs : ∑ k ∈ interval a L, root (2*T) ^ quad u b k = 0 := by
        rw [← hWT, ← b_sum_of_twisted]; exact hz
      obtain ⟨A', L', hz', h1, h2⟩ := exchangeB T hT u b d hd hdT a L hzs
      rw [← hWT] at h1 h2 hz'
      have hz'' : twistedSum 1 u b W A' L' = 0 := by rw [b_sum_of_twisted]; exact hz'
      have hWpW : ((W/p : ℕ) : ℤ) ∣ (W : ℤ) := ⟨p, by
        conv_lhs => rw [hWp]
        push_cast; ring⟩
      have hL' : ((W/p : ℕ) : ℤ) ∣ (L' : ℤ) := by
        have := dvd_add (hWpW.trans h1) hδ
        simpa using this
      rcases oneB s n W hn hW u b hyp d hd hdW p e hp hop he hne A' L' hz'' hL'
          (b_fib_gen W p e (2^s) hp hp2 he hWm hcp u b d hB hd hdW IH' A' L' hz'') with h | h
      · right
        have := dvd_sub h h1
        simpa using this
      · left
        have := dvd_sub h h2
        simpa using this
  -- second prime
  set r := n₁.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime hn₁1
  have hrn₁ : r ∣ n₁ := Nat.minFac_dvd n₁
  have hrn : r ∣ n := hne ▸ Dvd.dvd.mul_left hrn₁ _
  have hr2 := b_prime_odd r n hr hrn hn
  have hor : Odd r := hr.odd_of_ne_two hr2
  have hpr : p ≠ r := by rintro h; rw [← h] at hrn₁; exact hpn₁ hrn₁
  have hn₁0 : n₁ ≠ 0 := by rintro rfl; exact hpn₁ (dvd_zero _)
  obtain ⟨f, n₂, hrn₂, hne₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₁0 r hr.ne_one
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, pow_zero, one_mul] at hne₁; exact absurd (hne₁ ▸ hrn₁) hrn₂
    · exact h
  obtain ⟨hWr, altr⟩ := b_alt W r hr hr2 (hdvdW r hrn) u b d hB hd hdW IH' a L hz
  have hWp' : W = p * (W/p) := hWp
  have hWr' : W = r * (W/r) := hWr
  by_cases hn₂1 : n₂ = 1
  · rw [hn₂1, mul_one] at hne₁
    have hnpr : n = p^e * r^f := by rw [hne, hne₁]
    rcases altp with hLp | hδp <;> rcases altr with hLr | hδr
    · exact Or.inl (b_lcm W (W/p) (W/r) p r hp hr hpr hWp' hWr' _ hLp hLr)
    · have hc : Nat.Coprime p (2^s * r^f) := Nat.Coprime.mul_right (b_cop_two p s hp hp2)
        (Nat.Coprime.pow_right f ((Nat.coprime_primes hp hr).mpr hpr))
      have hWm : W = p^e * (2^s * r^f) := by rw [hW, hnpr]; ring
      exact twoB s n W hn hW u b hyp d hd hdW p r e f hp hr hpr hop hor he hf hnpr a L hz
        hLp hδr (b_fib_gen W p e _ hp hp2 he hWm hc u b d hB hd hdW IH' a L hz)
    · have hc : Nat.Coprime r (2^s * p^e) := Nat.Coprime.mul_right (b_cop_two r s hr hr2)
        (Nat.Coprime.pow_right e ((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)))
      have hWm : W = r^f * (2^s * p^e) := by rw [hW, hnpr]; ring
      exact twoB s n W hn hW u b hyp d hd hdW r p f e hr hp (Ne.symm hpr) hor hop hf he
        (by rw [hnpr, mul_comm]) a L hz hLr hδp
        (b_fib_gen W r f _ hr hr2 hf hWm hc u b d hB hd hdW IH' a L hz)
    · exact Or.inr (b_lcm W (W/p) (W/r) p r hp hr hpr hWp' hWr' _ hδp hδr)
  -- third prime: two of the three alternatives agree
  set q := n₂.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime hn₂1
  have hqn₂ : q ∣ n₂ := Nat.minFac_dvd n₂
  have hqn₁ : q ∣ n₁ := hne₁ ▸ Dvd.dvd.mul_left hqn₂ _
  have hqn : q ∣ n := hne ▸ Dvd.dvd.mul_left hqn₁ _
  have hq2 := b_prime_odd q n hq hqn hn
  have hpq : p ≠ q := by rintro h; rw [← h] at hqn₁; exact hpn₁ hqn₁
  have hrq : r ≠ q := by rintro h; rw [← h] at hqn₂; exact hrn₂ hqn₂
  obtain ⟨hWq, altq⟩ := b_alt W q hq hq2 (hdvdW q hqn) u b d hB hd hdW IH' a L hz
  rcases altp with hp1 | hp1 <;> rcases altr with hr1 | hr1
  · exact Or.inl (b_lcm W (W/p) (W/r) p r hp hr hpr hWp' hWr' _ hp1 hr1)
  · rcases altq with hq1 | hq1
    · exact Or.inl (b_lcm W (W/p) (W/q) p q hp hq hpq hWp' hWq _ hp1 hq1)
    · exact Or.inr (b_lcm W (W/r) (W/q) r q hr hq hrq hWr' hWq _ hr1 hq1)
  · rcases altq with hq1 | hq1
    · exact Or.inl (b_lcm W (W/r) (W/q) r q hr hq hrq hWr' hWq _ hr1 hq1)
    · exact Or.inr (b_lcm W (W/p) (W/q) p q hp hq hpq hWp' hWq _ hp1 hq1)
  · exact Or.inr (b_lcm W (W/p) (W/r) p r hp hr hpr hWp' hWr' _ hp1 hr1)

theorem b_nec_all (W : ℕ) : BNec W := by
  induction W using Nat.strong_induction_on with
  | _ W IH => exact b_nec_step W IH

theorem coreB : GoalB := by
  intro s n W hn hW u b hyp d hd hdW k0 L
  have hB : BHyp W u b := ⟨s, n, hn, hW, hyp⟩
  constructor
  · exact b_nec_all W u b d k0 L hB hd hdW
  · intro h
    have hs : 1 ≤ s := by rcases hyp with h | h <;> omega
    obtain ⟨T, hT, hWT⟩ := b_hyp_even hB
    have hW2 : W / 2 = T := by rw [hWT]; omega
    have hu : Even u ∨ 2 ∣ T := by
      rcases hyp with h' | h'
      · right
        have h4 : 4 ∣ W := by
          rw [hW]
          exact Dvd.dvd.mul_right (by
            rw [show (4 : ℕ) = 2^2 by norm_num]; exact Nat.pow_dvd_pow 2 h'.1) _
        omega
      · exact Or.inl h'.2.2.1
    have hdT : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ) := by rw [← hWT, ← hW2]; exact hdW
    rw [b_sum_of_twisted, hWT]
    exact b_suff T hT u b (b_hyp_odd hB) hu d hd hdT k0 L (by rw [← hWT]; exact h)

end GaussVanishing
