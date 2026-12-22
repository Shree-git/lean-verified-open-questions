import Lemmas.BDeep
import Lemmas.TranslateA

/-! Assertion B, descent by one odd prime `p` with `p^(i+1) ∥ W`: all `p^(i+1)`-fibres
vanish, and the divisibility conclusion holds at `W/p`. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_hyp_gcd {W : ℕ} {u b : ℤ} (h : BHyp W u b) (w : ℕ) (hw : Odd w) (hwW : w ∣ W) :
    Int.gcd u w = 1 := by
  obtain ⟨s, n, hn, hW, h | h⟩ := h
  · exact b_gcd_dvd u W w hwW h.2.1
  · refine b_gcd_dvd u n w ?_ h.2.1
    rw [hW] at hwW
    exact (Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr hw)).dvd_of_dvd_mul_left hwW

theorem b_fibre_shift (g g' : ℤ → ℤ) (c t : ℤ) (hg : ∀ k, g k = g' (k - t) + c)
    (m w : ℕ) (a : ℤ) (L : ℕ) (x : ℤ) :
    fibre (interval a L) g (fun k => root m ^ g k) w x =
      root m ^ c * fibre (interval (a - t) L) g' (fun k => root m ^ g' k) w (x - c) := by
  unfold fibre
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => k - t) (fun k => k + t) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, interval, Finset.mem_Ico] at hk ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : g' (k - t) - (x - c) = g k - x := by rw [hg]; ring
    rw [this]; exact hk.2
  · intro k hk
    simp only [Finset.mem_filter, interval, Finset.mem_Ico] at hk ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : g (k + t) - x = g' k - (x - c) := by rw [hg]; simp; ring
    rw [this]; exact hk.2
  · intro k _; simp
  · intro k _; simp
  · intro k _
    rw [hg, zpow_add₀ (b_root_ne _)]; ring

theorem b_phase_eq (u b : ℤ) (m : ℕ) : phase 1 u b m = fun k => root m ^ quad u b k := by
  funext k; simp [phase]

/-- All `p^(i+1)`-fibres vanish, for `W = p^(i+1) * m`. -/
theorem b_fibres (W p i m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hWm : W = p^(i+1) * m)
    (hc : Nat.Coprime p m) (u b d : ℤ) (hB : BHyp W u b) (hd : Odd d)
    (hdW : (W : ℤ) ∣ u*d + b - ((W/2 : ℕ) : ℤ))
    (IH : ∀ W', W' ∣ W → W' < W → BNec W') (a : ℤ) (L : ℕ)
    (hz : twistedSum 1 u b W a L = 0) (x : ℤ) :
    fibre (interval a L) (quad u b) (phase 1 u b m) (p^(i+1)) x = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨T, hT, hWT⟩ := b_hyp_even hB
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hWm; omega
    · exact h0
  have hpW : p ∣ W := hWm ▸ Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
  have hu := b_hyp_unit hB p hp hp2 hpW
  rw [b_phase_eq]
  have hsum : ∑ k ∈ interval a L, root (p^(i+1) * m) ^ quad u b k = 0 := by
    rw [← hWm, ← b_sum_of_twisted]; exact hz
  have hz2 := split_zero (interval a L) (quad u b) (fun _ => 1) (p^(i+1)) m 1
    (by positivity) hm0 one_pos (Nat.Coprime.pow_left _ hc)
    (Nat.coprime_one_right _) (fun _ _ => by simp) (by simpa using hsum)
  simp only [one_mul] at hz2
  -- m is even
  have hm2 : 2 ∣ m := by
    have : 2 ∣ p^(i+1) * m := hWm ▸ hWT ▸ dvd_mul_right 2 T
    exact (Nat.Coprime.pow_left (i+1) (Nat.coprime_two_right.mpr hpo)).symm.dvd_of_dvd_mul_left this
  obtain ⟨M, rfl⟩ := hm2
  have hM : 0 < M := by omega
  rcases i with _ | i
  · simp only [zero_add, pow_one] at hz2 ⊢
    exact simple_units _ _ u b p (2*M) hp hp2 hu hm0 hc
      (fun k _ => root_period _ hm0 _) hz2 x
  -- exponent at least two: translate so that `p^(i+2)` divides `b` and `d`
  have hwo : Odd (p^(i+2)) := hpo.pow
  have hwW : p^(i+2) ∣ W := hWm ▸ dvd_mul_right _ _
  obtain ⟨t, ht⟩ := choose_shift (p^(i+2)) u b hwo (b_hyp_gcd hB _ hwo hwW)
  have hzt := shift_zero 1 u b W a t L (by omega) one_ne_zero hz
  set b' := b + 2*u*t with hb'
  have hB' : BHyp W u b' := b_hyp_lin hB b' (by
    rw [hb']; exact (b_hyp_odd hB).add_even ⟨u*t, by ring⟩)
  have hW2 : W / 2 = p^(i+2) * M := by
    rw [hWm, show p^(i+1+1) * (2*M) = 2*(p^(i+2)*M) by ring, Nat.mul_div_cancel_left _ two_pos]
  have hdW2 : (p : ℤ)^(i+2) * (2*M) ∣ u*(d - 2*t) + b' - (p : ℤ)^(i+2) * M := by
    have e : u*(d - 2*t) + b' = u*d + b := by rw [hb']; ring
    rw [e]
    have := hdW
    rw [hW2, hWm] at this
    push_cast at this
    simpa [pow_succ] using this
  have hwd : (p : ℤ)^(i+2) ∣ d - 2*t := by
    have h1 : (p : ℤ)^(i+2) ∣ u*(d - 2*t) := by
      have h2 : (p : ℤ)^(i+2) ∣ u*(d - 2*t) + b' - (p : ℤ)^(i+2) * M :=
        (Dvd.intro _ rfl).trans hdW2
      have h3 : (p : ℤ)^(i+2) ∣ b' := by rw [hb']; exact_mod_cast ht
      have h4 := dvd_sub (dvd_add h2 (Dvd.intro M rfl)) h3
      simpa using h4
    have hg := b_hyp_gcd hB _ hwo hwW
    have hcop : IsCoprime ((p^(i+2) : ℕ) : ℤ) u :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hg).symm
    push_cast at hcop
    exact hcop.dvd_of_dvd_mul_left h1
  have hpar : Even u ∨ Even M := by
    rcases b_hyp_par hB with h | h
    · exact Or.inl h
    · right
      rw [hWm] at h
      have : 2 ∣ p^(i+2) * M := by
        have h' : 2 * 2 ∣ 2 * (p^(i+2) * M) := by
          rw [show 2 * (p^(i+2) * M) = p^(i+1+1) * (2*M) by ring]; exact h
        exact Nat.dvd_of_mul_dvd_mul_left two_pos h'
      exact even_iff_two_dvd.mpr
        ((Nat.Coprime.pow_left (i+2) (Nat.coprime_two_right.mpr hpo)).symm.dvd_of_dvd_mul_left this)
  have hWe : W = p*(p*(p^i*(2*M))) := by rw [hWm]; ring
  have IHc : BNec (p^i*(2*M)) := IH _ ⟨p*p, by rw [hWe]; ring⟩ (by
    rw [hWe, ← mul_assoc]; have : 0 < p^i*(2*M) := by positivity
    have h9 : 9 ≤ p*p := Nat.mul_le_mul hp3 hp3
    nlinarith)
  have hzt' : ∑ k ∈ interval (a - t) L, root (p*(p*(p^i*(2*M)))) ^ quad u b' k = 0 := by
    rw [← hWe, ← b_sum_of_twisted]; exact hzt
  have hfib := b_fib_deep p i M hp hp3 hM (by simpa using hc) u b' (d - 2*t) (hWe ▸ hB') hpar
    (by rw [hb']; exact_mod_cast ht) hwd (hd.sub_even ⟨t, by ring⟩) hdW2 IHc (a - t) L hzt'
  rw [b_fibre_shift (quad u b) (quad u b') (quad u b t) t (fun k => by rw [hb']; unfold quad; ring)]
  rw [hfib, mul_zero]

/-- Descent conclusion (1): divisibility at `W/p = p^i * m`. -/
theorem b_drop (W p i m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hWm : W = p^(i+1) * m)
    (hc : Nat.Coprime p m) (u b d : ℤ) (hB : BHyp W u b) (hd : Odd d)
    (hdW : (W : ℤ) ∣ u*d + b - ((W/2 : ℕ) : ℤ))
    (IH : ∀ W', W' ∣ W → W' < W → BNec W') (a : ℤ) (L : ℕ)
    (hz : twistedSum 1 u b W a L = 0) :
    ((p^i*m : ℕ) : ℤ) ∣ (L : ℤ) ∨ ((p^i*m : ℕ) : ℤ) ∣ dcentre a L - d := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hf := b_fibres W p i m hp hp2 hWm hc u b d hB hd hdW IH a L hz
  rw [b_phase_eq] at hf
  obtain ⟨T, hT, hWT⟩ := b_hyp_even hB
  have hm2 : 2 ∣ m := by
    have : 2 ∣ p^(i+1) * m := hWm ▸ hWT ▸ dvd_mul_right 2 T
    exact (Nat.Coprime.pow_left (i+1) (Nat.coprime_two_right.mpr hpo)).symm.dvd_of_dvd_mul_left this
  obtain ⟨M, rfl⟩ := hm2
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at hWm; simp at hWm; omega
    · exact h0
  have hpi : 0 < p^i := pow_pos hp.pos i
  have h1 := b_fibres_phase (interval a L) (quad u b) _ (p^(i+1)) (p^i) (pow_pos hp.pos _)
    (pow_dvd_pow p (Nat.le_succ i)) hf
  have h2 := b_combine (p^i) (2*M) hpi (by omega) (by nlinarith)
    (Nat.Coprime.pow_left i hc) _ _ h1
  have hWe : W = p * (p^i * (2*M)) := by rw [hWm]; ring
  obtain ⟨q, hq⟩ := hpo
  have hdW' : ((p^i*(2*M) : ℕ) : ℤ) ∣ u*d + b - ((p^i*(2*M)/2 : ℕ) : ℤ) := by
    have e1 : p^i*(2*M)/2 = p^i*M := by
      rw [show p^i*(2*M) = 2*(p^i*M) by ring, Nat.mul_div_cancel_left _ two_pos]
    have e2 : W/2 = p^(i+1)*M := by
      rw [hWm, show p^(i+1)*(2*M) = 2*(p^(i+1)*M) by ring, Nat.mul_div_cancel_left _ two_pos]
    rw [e1]
    rw [e2, hWm] at hdW
    obtain ⟨c, hc'⟩ := hdW
    refine ⟨p*c + q*1, ?_⟩
    have hqz : (p : ℤ) = 2*q+1 := by exact_mod_cast hq
    push_cast at hc' ⊢
    rw [pow_succ, hqz] at hc'
    rw [hqz]
    linear_combination hc'
  have hlt : p^i*(2*M) < W := by
    rw [hWe]; have : 0 < p^i*(2*M) := by positivity
    have := hp.two_le; nlinarith
  refine IH (p^i*(2*M)) ⟨p, by rw [hWe]; ring⟩ hlt u b d a L
    (b_hyp_div hB p hp hp2 hWe) hd hdW' (by rw [b_sum_of_twisted]; exact h2)

end GaussVanishing
