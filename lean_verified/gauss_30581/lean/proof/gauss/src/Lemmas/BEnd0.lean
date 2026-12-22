import Lemmas.BExchange
import Lemmas.Restrict
import Lemmas.PowerTransfer

/-! Assertion B, descent by one prime: fibre vanishing on the aligned interval,
the short end correction, and recombination of the two phases. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_antisym_zero (s : Finset ℤ) (g : ℤ → ℂ) (D : ℤ)
    (hs : ∀ k ∈ s, D - k ∈ s) (hg : ∀ k, g (D - k) = - g k) :
    ∑ k ∈ s, g k = 0 := by
  have h : ∑ k ∈ s, g k = ∑ k ∈ s, g (D - k) := by
    refine Finset.sum_nbij' (fun k => D - k) (fun k => D - k) hs hs
      (fun k _ => by ring) (fun k _ => by ring) (fun k _ => ?_)
    simp
  simp only [hg, Finset.sum_neg_distrib] at h
  have : (2 : ℂ) * ∑ k ∈ s, g k = 0 := by linear_combination h
  simpa using this

/-- Length case: a block of length a multiple of `h*(2M)` has all `h`-fibres zero. -/
theorem b_len_fibre (h M : ℕ) (hh : Odd h) (hM : 0 < M) (u b : ℤ)
    (hub : Odd (u * ((h*M : ℕ) : ℤ) + b)) (a : ℤ) (L₀ : ℕ) (hL : h*(2*M) ∣ L₀) (y : ℤ) :
    fibre (interval a L₀) (quad u b) (fun k => root (2*M) ^ quad u b k) h y = 0 := by
  have hW : 0 < 2*M := by omega
  have hhalf := b_root_half' M hM
  obtain ⟨c, hc⟩ := hub
  obtain ⟨g, hg⟩ := hh
  refine fibre_block a L₀ (quad u b) _ h (h*M) 2 (-1) (by norm_num) (by norm_num)
    (fun k => ?_) (fun k => ?_) ?_ y
  · show root (2*M) ^ quad u b (k + ((h*M : ℕ) : ℤ)) = -1 * root (2*M) ^ quad u b k
    have : root (2*M) ^ quad u b (k + ((h*M : ℕ) : ℤ)) = root (2*M) ^ (quad u b k + M) := by
      rw [root_eq _ hW]
      refine ⟨(h : ℤ) * (u*k + c) + g, ?_⟩
      have e1 : quad u b (k + ((h*M : ℕ) : ℤ)) - (quad u b k + M) =
          ((h*M : ℕ) : ℤ) * (2*u*k + (u * ((h*M : ℕ) : ℤ) + b)) - M := by
        unfold quad; ring
      rw [e1, hc]
      have hg' : (h : ℤ) = 2*g+1 := by exact_mod_cast hg
      push_cast
      rw [hg']; ring
    rw [this, zpow_add₀ (b_root_ne _), hhalf]; ring
  · refine ⟨M * (2*u*k + (u * ((h*M : ℕ) : ℤ) + b)), ?_⟩
    unfold quad; push_cast; ring
  · rw [show 2*(h*M) = h*(2*M) by ring]; exact hL

/-- Centre case: reflection in an odd double centre `D` negates the weight and
preserves each `h`-fibre. -/
theorem b_cen_fibre (h M : ℕ) (hM : 0 < M) (u b D : ℤ) (hD : Odd D)
    (h1 : ((2*M : ℕ) : ℤ) ∣ u*D + b - (M : ℤ)) (h2 : (h : ℤ) ∣ u*D + b)
    (a : ℤ) (L₀ : ℕ) (hc : dcentre a L₀ = D) (y : ℤ) :
    fibre (interval a L₀) (quad u b) (fun k => root (2*M) ^ quad u b k) h y = 0 := by
  unfold fibre
  refine b_antisym_zero _ _ D (fun k hk => ?_) (fun k => b_reflect_term M hM u b D hD h1 k)
  simp only [Finset.mem_filter, interval, Finset.mem_Ico] at hk ⊢
  unfold dcentre at hc
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have : quad u b (D - k) - y = (quad u b k - y) + (D - k - k) * (u*(D - k + k) + b) := by
    rw [← b_quad_diff]; ring
  rw [this]
  refine dvd_add hk.2 (Dvd.dvd.mul_left ?_ _)
  rw [show D - k + k = D by ring]; exact h2

/-- Short end correction: if the `h`-fibres of the actual interval equal (up to a
global sign) those of a short interval, then all `p h`-fibres vanish. -/
theorem b_short (p j m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hj : 1 ≤ j) (hm : 0 < m)
    (hc : Nat.Coprime p m) (u b : ℤ) (hu : ¬(p : ℤ) ∣ u) (hb : (p : ℤ) ∣ b)
    (V : ℤ → ℂ) (hV : ∀ k, V k ^ m = 1) (a : ℤ) (L : ℕ)
    (hz : ∑ k ∈ interval a L, V k * root (p^(j+1)) ^ quad u b k = 0)
    (c : ℤ) (r : ℕ) (hr : r < p)
    (hJ : (∀ y, fibre (interval a L) (quad u b) V (p^j) y =
              fibre (interval c r) (quad u b) V (p^j) y) ∨
          (∀ y, fibre (interval a L) (quad u b) V (p^j) y =
              - fibre (interval c r) (quad u b) V (p^j) y)) (y : ℤ) :
    fibre (interval a L) (quad u b) V (p^(j+1)) y = 0 := by
  by_cases hx : ∃ k ∈ interval a L, ((p^(j+1) : ℕ) : ℤ) ∣ quad u b k - y
  swap
  · push_neg at hx
    unfold fibre
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    exact absurd hk.2 (hx k hk.1)
  obtain ⟨x, -, hxy⟩ := hx
  rw [← b_fibre_congr _ _ _ _ _ _ hxy]
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsplit := split_lifts (interval a L) (quad u b) V p j m hp hm hc
    (fun k _ => hV k) hz (quad u b x)
  have hr' : ∀ k : ℤ, ((p^j : ℕ) : ℤ) ∣ quad u b k - quad u b x →
      (p : ℤ) ∣ k - x ∨ (p : ℤ) ∣ k + x := by
    intro k hk
    have hpj : (p : ℤ) ∣ ((p^j : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self _ (by omega)
    rw [b_quad_diff] at hk
    rcases hpz.dvd_or_dvd (hpj.trans hk) with h1 | h1
    · exact Or.inl h1
    · right
      have : (p : ℤ) ∣ u * (k + x) := (dvd_add_left hb).mp h1
      rcases hpz.dvd_or_dvd this with h3 | h3
      · exact absurd h3 hu
      · exact h3
  have hzero := short_fibre_zero c r p (p^j) m hp3 hr hm (quad u b) V hV x hr'
    ((interval a L).filter fun k => ((p^(j+1) : ℕ) : ℤ) ∣ quad u b k - quad u b x) (by
      rcases hJ with hJ | hJ
      · left
        rw [← hJ, hsplit]; rfl
      · right
        rw [← neg_eq_iff_eq_neg.mpr (hJ (quad u b x)), neg_neg, hsplit]; rfl)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases hJ with hJ | hJ
  · have := hJ (quad u b x)
    rw [hzero, hsplit] at this
    exact (mul_eq_zero.mp this).resolve_left hp0
  · have := hJ (quad u b x)
    rw [hzero, neg_zero, hsplit] at this
    exact (mul_eq_zero.mp this).resolve_left hp0

/-- Vanishing of all `w`-fibres of the weight `V` kills `V` times any `w`-periodic
phase, here `root h` with `h ∣ w`. -/
theorem b_fibres_phase (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w h : ℕ) (hw : 0 < w)
    (hhw : h ∣ w) (hz : ∀ x, fibre s f V w x = 0) :
    ∑ k ∈ s, V k * root h ^ f k = 0 := by
  refine all_fibres_zero s f (fun k => V k * root h ^ f k) w hw fun x => ?_
  unfold fibre
  have : ∀ k ∈ s.filter (fun k => (w : ℤ) ∣ f k - x),
      V k * root h ^ f k = root h ^ x * V k := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    have hd : (h : ℤ) ∣ f k - x := (Int.natCast_dvd_natCast.mpr hhw).trans hk.2
    obtain ⟨q, hq⟩ := hd
    have : f k = x + h*q := by linarith
    rw [this, zpow_add₀ (b_root_ne _), zpow_mul, zpow_natCast,
      (root_primitive h (Nat.pos_of_dvd_of_pos hhw hw)).pow_eq_one, one_zpow]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have h0 := hz x
  unfold fibre at h0
  rw [h0, mul_zero]

/-- Recombine coprime phases: `∑ root m^f root h^f = 0` implies `∑ root (h m)^f = 0`. -/
theorem b_combine (h m : ℕ) (hh : 0 < h) (hm : 0 < m) (h1 : 1 < h*m)
    (hc : Nat.Coprime h m) (s : Finset ℤ) (f : ℤ → ℤ)
    (hz : ∑ k ∈ s, root m ^ f k * root h ^ f k = 0) :
    ∑ k ∈ s, root (h*m) ^ f k = 0 := by
  have hN : 0 < h*m := Nat.mul_pos hh hm
  have hterm : ∀ k, root m ^ f k * root h ^ f k = (root (h*m) ^ f k)^(h+m) := by
    intro k
    rw [pow_add, scale_down h m hm, ← scale_down m h hh, Nat.mul_comm m h]
  simp_rw [hterm] at hz
  have hcop : Nat.Coprime (h+m) (h*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_self_add_left]; exact hc.symm
    · rw [Nat.coprime_add_self_left]; exact hc
  obtain ⟨c, -, hc'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
  have hmod : (h+m)*c ≡ 1 [MOD h*m] := by
    rw [Nat.ModEq, hc', Nat.one_mod_eq_one.mpr (by omega)]
  have hcc : Nat.Coprime c (h*m) := Nat.coprime_of_mul_modEq_one (h+m) (by
    show c*(h+m) % (h*m) = 1 % (h*m)
    rw [Nat.mul_comm c]; exact hmod)
  have := power_zero s (fun k => (root (h*m) ^ f k)^(h+m)) (h*m) c hN hcc
    (fun k _ => by rw [← pow_mul, Nat.mul_comm (h+m), pow_mul, root_period _ hN, one_pow]) hz
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul]
  have hq : (h+m)*c = h*m * ((h+m)*c / (h*m)) + 1 := by
    have := Nat.div_add_mod ((h+m)*c) (h*m)
    rw [hc'] at this; omega
  rw [hq, pow_add, pow_mul, root_period _ hN, one_pow, one_mul, pow_one]

end GaussVanishing
