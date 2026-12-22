import Lemmas.BDefs

/-! Assertion B, descent at a prime of exponent at least two, in coordinates where
the prime power divides the linear coefficient and the centre: all prime-power
fibres vanish. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_hJ_right (a : ℤ) (L₀ r : ℕ) (f : ℤ → ℤ) (V : ℤ → ℂ) (h : ℕ)
    (h0 : ∀ y, fibre (interval a L₀) f V h y = 0) :
    ∀ y, fibre (interval a (L₀+r)) f V h y = fibre (interval (a+L₀) r) f V h y := by
  intro y; rw [fibre_add, h0, zero_add]

theorem b_hJ_left (a : ℤ) (r L₀ : ℕ) (f : ℤ → ℤ) (V : ℤ → ℂ) (h : ℕ)
    (h0 : ∀ y, fibre (interval (a+r) L₀) f V h y = 0) :
    ∀ y, fibre (interval a (r+L₀)) f V h y = fibre (interval a r) f V h y := by
  intro y; rw [fibre_add, h0, add_zero]

theorem b_hJ_over (a : ℤ) (L r : ℕ) (f : ℤ → ℤ) (V : ℤ → ℂ) (h : ℕ)
    (h0 : ∀ y, fibre (interval a (L+r)) f V h y = 0) :
    ∀ y, fibre (interval a L) f V h y = - fibre (interval (a+L) r) f V h y := by
  intro y; have := h0 y; rw [fibre_add] at this; linear_combination this

theorem b_sum_of_twisted (u b : ℤ) (W : ℕ) (a : ℤ) (L : ℕ) :
    twistedSum 1 u b W a L = ∑ k ∈ interval a L, root W ^ quad u b k := by
  rw [twisted_eq]; simp

theorem b_cen_cond (p i M : ℕ) (hpo : Odd p) (u b d D : ℤ) (hd : Odd d)
    (hdW : (p : ℤ)^(i+2) * (2*M) ∣ u*d + b - (p : ℤ)^(i+2) * M)
    (hD : (p : ℤ)^(i+1) * (2*M) ∣ D - d) :
    Odd D ∧ ((2*M : ℕ) : ℤ) ∣ u*D + b - (M : ℤ) ∧ ((p^(i+1) : ℕ) : ℤ) ∣ u*D + b := by
  obtain ⟨cW, hcW⟩ := hdW
  obtain ⟨cD, hcD⟩ := hD
  have hP2 : Odd ((p : ℤ)^(i+2)) := (by exact_mod_cast hpo : Odd (p : ℤ)).pow
  obtain ⟨r2, hr2⟩ := hP2
  refine ⟨?_, ?_, ?_⟩
  · have : D = d + 2 * ((p : ℤ)^(i+1) * M * cD) := by linear_combination hcD
    rw [this]; exact hd.add_even (even_two_mul _)
  · refine ⟨(p : ℤ)^(i+2) * cW + r2 + u * (p : ℤ)^(i+1) * cD, ?_⟩
    push_cast
    linear_combination hcW + u * hcD + (M : ℤ) * hr2
  · refine ⟨p * M + p * (2*M) * cW + u * (2*M) * cD, ?_⟩
    push_cast
    linear_combination hcW + u * hcD

theorem b_fib_deep (p i M : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 0 < M)
    (hc : Nat.Coprime p (2*M)) (u b d : ℤ)
    (hB : BHyp (p*(p*(p^i*(2*M)))) u b) (hpar : Even u ∨ Even M)
    (hwb : (p : ℤ)^(i+2) ∣ b) (hwd : (p : ℤ)^(i+2) ∣ d) (hd : Odd d)
    (hdW : (p : ℤ)^(i+2) * (2*M) ∣ u*d + b - (p : ℤ)^(i+2) * M)
    (IH : BNec (p^i*(2*M))) (a : ℤ) (L : ℕ)
    (hz : ∑ k ∈ interval a L, root (p*(p*(p^i*(2*M)))) ^ quad u b k = 0) (y : ℤ) :
    fibre (interval a L) (quad u b) (fun k => root (2*M) ^ quad u b k) (p^(i+2)) y = 0 := by
  have hp0 : 0 < p := hp.pos
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hu : ¬ (p : ℤ) ∣ u := b_hyp_unit hB p hp (by omega) (dvd_mul_right _ _)
  have hb := b_hyp_odd hB
  set m' : ℕ := p^i*(2*M) with hm'
  have hm'0 : 0 < m' := by positivity
  have hWeq : p*(p*m') = p^(i+2)*(2*M) := by rw [hm']; ring
  -- the split weight form
  have hz2 : ∑ k ∈ interval a L, root (2*M) ^ quad u b k * root (p^(i+2)) ^ quad u b k = 0 := by
    have := split_zero (interval a L) (quad u b) (fun _ => 1) (p^(i+2)) (2*M) 1
      (by positivity) (by omega) one_pos (Nat.Coprime.pow_left _ hc)
      (Nat.coprime_one_right _) (fun _ _ => by simp) (by
        rw [← hWeq]; simpa using hz)
    simpa using this
  -- write b = p * b₁ and d = p * d₀
  obtain ⟨cb, hcb⟩ := hwb
  obtain ⟨cd, hcd⟩ := hwd
  set b₁ : ℤ := (p : ℤ)^(i+1) * cb with hb₁
  set d₀ : ℤ := (p : ℤ)^(i+1) * cd with hd₀
  have hbb : b = p * b₁ := by rw [hcb, hb₁]; ring
  have hdd : d = p * d₀ := by rw [hcd, hd₀]; ring
  have hb₁o : Odd b₁ := by rw [hbb] at hb; exact (Int.odd_mul.mp hb).2
  have hd₀o : Odd d₀ := by rw [hdd] at hd; exact (Int.odd_mul.mp hd).2
  -- the child
  obtain ⟨A', l, h1, h2, h3, h4, hch⟩ := restrict_child 1 u b₁ p m' 1 a L hp hu hm'0 one_pos
    (Nat.coprime_one_right _) (one_pow _) (by rw [b_sum_of_twisted, ← hbb]; exact hz)
  rw [one_pow] at hch
  have hBc : BHyp m' u b₁ :=
    b_hyp_lin (b_hyp_div (b_hyp_div hB p hp (by omega) rfl) p hp (by omega) rfl) b₁ hb₁o
  have hm'2 : m' / 2 = p^i * M := by
    rw [hm', show p^i*(2*M) = 2*(p^i*M) by ring, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨q, hq⟩ := hpo
  obtain ⟨cW, hcW⟩ := hdW
  have hcen : (m' : ℤ) ∣ u*d₀ + b₁ - ((m'/2 : ℕ) : ℤ) := by
    rw [hm'2]
    refine ⟨p * cW + q, ?_⟩
    have e1 : (p : ℤ) * ((p : ℤ)^(i+1) * (u*d₀ + b₁ - (p : ℤ)^(i+1) * M)) =
        (p : ℤ) * ((p : ℤ)^(i+1) * ((p : ℤ)^(i+1) * (2*M) * cW)) := by
      have : u*d + b - (p : ℤ)^(i+2) * M = (p : ℤ) * (u*d₀ + b₁ - (p : ℤ)^(i+1) * M) := by
        rw [hdd, hbb]; ring
      rw [this] at hcW
      have hpi : (p : ℤ)^(i+2) = p * p^(i+1) := by ring
      rw [hpi] at hcW
      linear_combination (p : ℤ)^(i+1) * hcW
    have hp1 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpp : (p : ℤ)^(i+1) ≠ 0 := pow_ne_zero _ hp1
    have e2 := mul_left_cancel₀ hpp (mul_left_cancel₀ hp1 e1)
    rw [hm']; push_cast
    have hqz : (p : ℤ) = 2*q+1 := by exact_mod_cast hq
    have : u*d₀ + b₁ = (p : ℤ)^(i+1) * M + (p : ℤ)^(i+1) * (2*M) * cW := by linarith
    rw [this, pow_succ, hqz]; ring
  have hIH := IH u b₁ d₀ A' l hBc hd₀o hcen hch
  set V : ℤ → ℂ := fun k => root (2*M) ^ quad u b k with hVdef
  have hV : ∀ k, V k ^ (2*M) = 1 := fun k => root_period _ (by omega) _
  have hbp : (p : ℤ) ∣ b := ⟨b₁, hbb⟩
  have hz3 : ∑ k ∈ interval a L, V k * root (p^(i+1+1)) ^ quad u b k = 0 := hz2
  have hpi : Odd (p^(i+1)) := (hp.odd_of_ne_two (by omega)).pow
  have hdW' : (p : ℤ)^(i+2) * (2*M) ∣ u*d + b - (p : ℤ)^(i+2) * M := ⟨cW, hcW⟩
  show fibre (interval a L) (quad u b) V (p^(i+1+1)) y = 0
  by_cases hl : (m' : ℤ) ∣ (l : ℤ)
  · have hub : Odd (u * ((p^(i+1)*M : ℕ) : ℤ) + b) := by
      refine Even.add_odd ?_ hb
      rcases hpar with hu2 | hM2
      · exact hu2.mul_right _
      · refine Even.mul_left ?_ _
        exact (Int.even_coe_nat _).mpr (hM2.mul_left _)
    have hL : p^(i+1)*(2*M) ∣ p*l := by
      have := Int.natCast_dvd_natCast.mp hl
      rw [show p^(i+1)*(2*M) = p*m' by rw [hm']; ring]
      exact mul_dvd_mul_left p this
    have h0 : ∀ y, fibre (interval a (p*l)) (quad u b) V (p^(i+1)) y = 0 :=
      fun y => b_len_fibre (p^(i+1)) M hpi hM u b hub a (p*l) hL y
    have e3 : (p : ℤ)*(A' + l) = p*A' + ((p*l : ℕ) : ℤ) := by push_cast; ring
    rw [e3] at h3 h4
    generalize (p : ℤ)*A' = X at h1 h2 h3 h4
    rcases le_or_gt (p*l) L with hle | hlt
    · obtain ⟨r, rfl⟩ : ∃ r, L = p*l + r := ⟨L - p*l, by omega⟩
      exact b_short p (i+1) (2*M) hp hp3 (by omega) (by omega) hc u b hu hbp V hV a _ hz3
        (a + ((p*l : ℕ) : ℤ)) r (by push_cast at h3 h1 h2 ⊢; omega)
        (Or.inl (b_hJ_right a (p*l) r _ _ _ h0)) y
    · obtain ⟨r, hr⟩ : ∃ r, p*l = L + r := ⟨p*l - L, by omega⟩
      have h0' : ∀ y, fibre (interval a (L+r)) (quad u b) V (p^(i+1)) y = 0 := by
        rw [← hr]; exact h0
      exact b_short p (i+1) (2*M) hp hp3 (by omega) (by omega) hc u b hu hbp V hV a L hz3
        (a + L) r (by rw [hr] at h4; push_cast at h4 h1 h2 ⊢; omega)
        (Or.inr (b_hJ_over a L r _ _ _ h0')) y
  · have hl0 : l ≠ 0 := by rintro rfl; exact hl (by simp)
    obtain ⟨l₁, rfl⟩ : ∃ l₁, l = l₁ + 1 := ⟨l - 1, by omega⟩
    obtain ⟨cq, hcq⟩ := hIH.resolve_left hl
    set D₀ : ℤ := 2*((p : ℤ)*A') + ((p*l₁ : ℕ) : ℤ) with hD₀
    have hDd : (p : ℤ)^(i+1) * (2*M) ∣ D₀ - d := by
      refine ⟨cq, ?_⟩
      unfold dcentre at hcq
      rw [hD₀, hdd, hm'] at *
      push_cast at hcq ⊢
      linear_combination (p : ℤ) * hcq
    obtain ⟨hDo, hh1, hh2⟩ := b_cen_cond p i M (hp.odd_of_ne_two (by omega)) u b d D₀ hd hdW' hDd
    have e3 : (p : ℤ)*(A' + ((l₁+1 : ℕ) : ℤ)) = p*A' + ((p*l₁ : ℕ) : ℤ) + p := by
      push_cast; ring
    rw [e3] at h3 h4
    have hcen0 : ∀ (a₀ : ℤ) (L₀ : ℕ), dcentre a₀ L₀ = D₀ →
        ∀ y, fibre (interval a₀ L₀) (quad u b) V (p^(i+1)) y = 0 :=
      fun a₀ L₀ hc0 y => b_cen_fibre (p^(i+1)) M hM u b D₀ hDo hh1 hh2 a₀ L₀ hc0 y
    rw [hD₀] at hcen0
    generalize (p : ℤ)*A' = X at h1 h2 h3 h4 hcen0
    generalize p*l₁ = n₁ at h3 h4 hcen0
    obtain ⟨s, hs⟩ : ∃ s : ℕ, X = a + s := ⟨(X - a).toNat, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, a + L - 1 = X + n₁ + t := ⟨(a + L - 1 - X - n₁).toNat, by omega⟩
    rcases le_or_gt t s with hts | hst
    · obtain ⟨r, rfl⟩ : ∃ r, L = (s - t) + (n₁ + 1 + 2*t) := ⟨s - t, by omega⟩
      have h0 := hcen0 (a + ((s - t : ℕ) : ℤ)) (n₁ + 1 + 2*t) (by unfold dcentre; push_cast; omega)
      exact b_short p (i+1) (2*M) hp hp3 (by omega) (by omega) hc u b hu hbp V hV a _ hz3
        a (s - t) (by omega) (Or.inl (b_hJ_left a (s - t) _ _ _ _ h0)) y
    · obtain ⟨r, rfl⟩ : ∃ r, L = (n₁ + 1 + 2*s) + (t - s) := ⟨t - s, by omega⟩
      have h0 := hcen0 a (n₁ + 1 + 2*s) (by unfold dcentre; push_cast; omega)
      exact b_short p (i+1) (2*M) hp hp3 (by omega) (by omega) hc u b hu hbp V hV a _ hz3
        (a + ((n₁ + 1 + 2*s : ℕ) : ℤ)) (t - s) (by omega)
        (Or.inl (b_hJ_right a _ (t - s) _ _ _ h0)) y

end GaussVanishing
