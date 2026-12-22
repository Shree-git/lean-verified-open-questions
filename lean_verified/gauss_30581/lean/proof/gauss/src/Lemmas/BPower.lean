import Lemmas.Endpoint
import Lemmas.Goals

/-! Assertion B when the modulus is a power of two. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_root_ne (N : ℕ) : root N ≠ 0 := by
  unfold root e
  exact Complex.exp_ne_zero _

theorem b_quad_diff (u b x y : ℤ) :
    quad u b x - quad u b y = (x-y)*(u*(x+y)+b) := by
  unfold quad; ring

/-- A geometric sum of a primitive `W`-th root over an interval. -/
theorem b_geom (W : ℕ) (hW : 2 ≤ W) (a : ℤ) (L : ℕ) :
    ∑ k ∈ interval a L, root W ^ k = 0 ↔ (W : ℤ) ∣ (L : ℤ) := by
  have hp := root_primitive W (by omega)
  have h1 : root W ≠ 1 := hp.ne_one (by omega)
  have h0 := b_root_ne W
  rw [interval_range]
  have : ∑ j ∈ range L, root W ^ (a + (j : ℤ)) =
      root W ^ a * ∑ j ∈ range L, root W ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_add₀ h0, zpow_natCast]
  rw [this, geom_sum_eq h1, mul_eq_zero, div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  simp only [zpow_ne_zero a h0, false_or, h1, or_false]
  rw [hp.pow_eq_one_iff_dvd]
  exact Int.natCast_dvd_natCast.symm

/-- Selecting one residue class from a full period. -/
theorem b_sel (W : ℕ) (hW : 0 < W) (g : ℤ → ℂ)
    (hg : ∀ x y : ℤ, (W : ℤ) ∣ x - y → g x = g y) (r : ℤ)
    (P : ℤ → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ (W : ℤ) ∣ x - r) :
    ∑ x ∈ interval 0 W, (if P x then g x else 0) = g r := by
  have hWz : (0 : ℤ) < W := by exact_mod_cast hW
  have hm : r % W ∈ interval 0 W := by
    rw [mem_interval]
    exact ⟨Int.emod_nonneg _ hWz.ne', by simpa using Int.emod_lt_of_pos r hWz⟩
  have hdr : (W : ℤ) ∣ r % W - r := by
    have := Int.emod_add_mul_ediv r W
    exact ⟨-(r / W), by linarith⟩
  rw [Finset.sum_eq_single_of_mem (r % W) hm]
  · rw [ite_eq_left ((hP _).mpr hdr)]
    exact hg _ _ hdr
  · intro x hx hne
    rw [ite_eq_right]
    intro hPx
    apply hne
    rw [mem_interval] at hx
    have h1 : r % (W : ℤ) = x % W := Int.modEq_iff_dvd.mpr ((hP x).mp hPx)
    rw [h1]
    exact (Int.emod_eq_of_lt hx.1 (by simpa using hx.2)).symm

theorem b_fibre_congr (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w : ℕ) (x y : ℤ)
    (h : (w : ℤ) ∣ x - y) : fibre s f V w x = fibre s f V w y := by
  unfold fibre
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [show f k - y = (f k - x) + (x - y) by ring]
  exact (dvd_add_left h).symm

theorem b_odd_cop (A : ℤ) (hA : Odd A) (n : ℕ) : IsCoprime A ((2 : ℤ)^n) := by
  apply IsCoprime.pow_right
  obtain ⟨m, rfl⟩ := hA
  exact ⟨1, -m, by ring⟩

theorem b_root_half (t : ℕ) : root (2^(t+2)) ^ ((2^(t+1) : ℕ) : ℤ) = -1 := by
  rw [← e_div]
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I *
      ((((2^(t+1) : ℕ) : ℤ) : ℝ) / ((2^(t+2) : ℕ) : ℝ) : ℝ)) = Real.pi * Complex.I := by
    have h2 : (((2^(t+1) : ℕ) : ℤ) : ℝ) / ((2^(t+2) : ℕ) : ℝ) = 1/2 := by
      push_cast
      rw [pow_succ, pow_succ, pow_succ]
      field_simp
    rw [h2]
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- The power-of-two case with `W = 2^(t+2)`. -/
theorem b_power_even (t : ℕ) (u b : ℤ) (hu : Int.gcd u (2^(t+2) : ℕ) = 1) (hb : Odd b)
    (d : ℤ) (hdW : ((2^(t+2) : ℕ) : ℤ) ∣ u*d + b - ((2^(t+1) : ℕ) : ℤ))
    (k0 : ℤ) (L : ℕ)
    (hz : ∑ k ∈ interval k0 L, root (2^(t+2)) ^ quad u b k = 0) :
    ((2^(t+2) : ℕ) : ℤ) ∣ (L : ℤ) ∨ ((2^(t+2) : ℕ) : ℤ) ∣ dcentre k0 L - d := by
  set W : ℕ := 2^(t+2) with hWdef
  set H : ℕ := 2^(t+1) with hHdef
  have hWpos : 0 < W := by positivity
  have hW2 : 2 ≤ W := by
    rw [hWdef, pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := t); omega
  have hWz : (W : ℤ) = 2^(t+2) := by rw [hWdef]; push_cast; ring
  have hHz : (H : ℤ) = 2^(t+1) := by rw [hHdef]; push_cast; ring
  set ζ := root W with hζ
  have hζ0 : ζ ≠ 0 := b_root_ne W
  have hζH : ζ ^ (H : ℤ) = -1 := b_root_half t
  have hper : ∀ x y : ℤ, (W : ℤ) ∣ x - y → ζ ^ x = ζ ^ y := fun x y h =>
    (root_eq W hWpos x y).mpr h
  have hcop : IsCoprime u (W : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hu
  have huo : Odd u := by
    rcases Int.even_or_odd u with he | ho
    · exfalso
      obtain ⟨r, hr⟩ := he
      obtain ⟨α, β, hab⟩ := hcop
      have : (2 : ℤ) ∣ 1 := ⟨α * r + β * 2^(t+1), by rw [← hab, hr, hWz]; ring⟩
      omega
    · exact ho
  obtain ⟨u₁, hu₁⟩ := huo
  obtain ⟨b₁, hb₁⟩ := hb
  set c : ℤ := d + H with hc
  -- the second root of `quad u b k = quad u b x`
  have key1 : ∀ k x : ℤ, (W : ℤ) ∣ u*(k+x)+b ↔ (W : ℤ) ∣ k + x - c := by
    intro k x
    obtain ⟨r, hr⟩ := hdW
    have he : u*(k+x)+b = (k + x - c) * u + W * (r + u₁ + 1) := by
      have : (W : ℤ) = 2 * H := by rw [hWz, hHz]; ring
      rw [hc, this]
      rw [this] at hr
      rw [hu₁] at hr ⊢
      linear_combination hr
    rw [he, dvd_add_left (dvd_mul_right _ _)]
    exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩
  have key2 : ∀ k x : ℤ, ((W : ℤ) ∣ quad u b k - quad u b x ↔
      ((W : ℤ) ∣ k - x ∨ (W : ℤ) ∣ k + x - c)) ∧
      ¬((W : ℤ) ∣ k - x ∧ (W : ℤ) ∣ k + x - c) := by
    intro k x
    rw [b_quad_diff, ← key1]
    have hsum : Odd ((k - x) + (u*(k+x)+b)) :=
      ⟨k + u₁*(k+x) + b₁, by rw [hu₁, hb₁]; ring⟩
    have h2W : (2 : ℤ) ∣ W := ⟨2^(t+1), by rw [hWz]; ring⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · rcases Int.even_or_odd (k - x) with he | ho
      · have hob : Odd (u*(k+x)+b) := by
          have := hsum.sub_even he
          simpa using this
        left
        have hc' : IsCoprime (W : ℤ) (u*(k+x)+b) := by
          rw [hWz]; exact (b_odd_cop _ hob _).symm
        exact hc'.dvd_of_dvd_mul_right h
      · right
        have hc' : IsCoprime (W : ℤ) (k - x) := by
          rw [hWz]; exact (b_odd_cop _ ho _).symm
        exact hc'.dvd_of_dvd_mul_left h
    · rcases h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    · have e1 := dvd_trans h2W h1
      have e2 := dvd_trans h2W h2
      have : Even ((k - x) + (u*(k+x)+b)) :=
        (even_iff_two_dvd.mpr e1).add (even_iff_two_dvd.mpr e2)
      exact (Int.not_even_iff_odd.mpr hsum) this
  -- fibre counts
  set I := interval k0 L with hI
  let V1 : ℤ → ℂ := fun _ => 1
  have hfib : ∀ x : ℤ, fibre I (quad u b) V1 W (quad u b x) =
      ∑ k ∈ I, ((if (W : ℤ) ∣ k - x then (1 : ℂ) else 0) +
        (if (W : ℤ) ∣ k + x - c then (1 : ℂ) else 0)) := by
    intro x
    unfold fibre
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hiff, hnot⟩ := key2 k x
    by_cases h1 : (W : ℤ) ∣ k - x
    · have h2 : ¬(W : ℤ) ∣ k + x - c := fun h2 => hnot ⟨h1, h2⟩
      rw [ite_eq_left (hiff.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right h2]; simp [V1]
    · by_cases h2 : (W : ℤ) ∣ k + x - c
      · rw [ite_eq_left (hiff.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]; simp [V1]
      · have h3 : ¬(W : ℤ) ∣ quad u b k - quad u b x := fun h3 =>
          (hiff.mp h3).elim h1 h2
        rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]; simp
  have hsumx : ∀ e : ℤ, ∑ x ∈ interval 0 W, ζ ^ x * fibre I (quad u b) V1 W (quad u b (x + e)) =
      ∑ k ∈ I, (ζ ^ (k - e) + ζ ^ (c - e - k)) := by
    intro e
    simp_rw [hfib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : ∀ x : ℤ, ζ ^ x * ((if (W : ℤ) ∣ k - (x + e) then (1 : ℂ) else 0) +
        (if (W : ℤ) ∣ k + (x + e) - c then (1 : ℂ) else 0)) =
        (if (W : ℤ) ∣ k - (x + e) then ζ ^ x else 0) +
        (if (W : ℤ) ∣ k + (x + e) - c then ζ ^ x else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine b_sel W hWpos _ hper (k - e) _ fun x => ?_
      rw [show x - (k - e) = -(k - (x + e)) by ring, dvd_neg]
    · refine b_sel W hWpos _ hper (c - e - k) _ fun x => ?_
      rw [show x - (c - e - k) = k + (x + e) - c by ring]
  -- the lift relation from vanishing
  have hlift : ∀ x : ℤ, fibre I (quad u b) V1 W (quad u b (x + H)) =
      fibre I (quad u b) V1 W (quad u b x) := by
    intro x
    rw [b_fibre_congr I (quad u b) V1 W (quad u b (x + H)) (quad u b x + H)]
    · have hz' : ∑ k ∈ I, V1 k * root (2^(t+1+1)) ^ quad u b k = 0 := by
        simpa [V1] using hz
      have := lift_eq I (quad u b) V1 2 (t+1) 1 Nat.prime_two one_pos
        (Nat.coprime_one_right 2) (fun k _ => by simp [V1]) hz'
        (quad u b x + H) (quad u b x) ⟨1, by rw [hHz]; push_cast; ring⟩
      exact this
    · refine ⟨u*x + u*2^t + b₁, ?_⟩
      rw [show quad u b (x + H) - (quad u b x + H) =
        (quad u b (x + H) - quad u b x) - H by ring, b_quad_diff, hWz, hHz, hb₁]
      ring
  have hY : ∑ k ∈ I, (ζ ^ (k - 0) + ζ ^ (c - 0 - k)) =
      ∑ k ∈ I, (ζ ^ (k - H) + ζ ^ (c - H - k)) := by
    rw [← hsumx, ← hsumx]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, hlift]
  have hneg : ∀ y : ℤ, ζ ^ (y - (H : ℤ)) = -ζ ^ y := by
    intro y
    rw [zpow_sub₀ hζ0, hζH, div_neg, div_one]
  simp_rw [sub_zero] at hY
  simp_rw [show ∀ k : ℤ, c - H - k = (c - k) - H from fun k => by ring, hneg] at hY
  have hY0 : ∑ k ∈ I, (ζ ^ k + ζ ^ (c - k)) = 0 := by
    have hsum : ∑ k ∈ I, (-ζ ^ k + -ζ ^ (c - k)) = -∑ k ∈ I, (ζ ^ k + ζ ^ (c - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have := hY
    rw [hsum] at this
    have h2 : (2 : ℂ) * ∑ k ∈ I, (ζ ^ k + ζ ^ (c - k)) = 0 := by
      linear_combination this
    simpa using h2
  -- reflect the second sum
  have hc' : ∀ k : ℤ, ζ ^ (c - k) = -ζ ^ (d - k) := by
    intro k
    rw [hc, show d + (H : ℤ) - k = (d - k) + H by ring, zpow_add₀ hζ0, hζH]; ring
  simp_rw [hc'] at hY0
  have hrefl : ∑ k ∈ I, ζ ^ (d - k) = ζ ^ (d - dcentre k0 L) * ∑ k ∈ I, ζ ^ k := by
    rw [← interval_reflect (fun k => ζ ^ (d - k)) k0 L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show ζ ^ (d - (dcentre k0 L - k)) = ζ ^ (d - dcentre k0 L) * ζ ^ k
    rw [← zpow_add₀ hζ0]; ring_nf
  have hfin : (1 - ζ ^ (d - dcentre k0 L)) * ∑ k ∈ I, ζ ^ k = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hY0
    linear_combination hY0 + hrefl
  rcases mul_eq_zero.mp hfin with h | h
  · right
    have h1 : ζ ^ (d - dcentre k0 L) = ζ ^ (0 : ℤ) := by rw [zpow_zero]; linear_combination -h
    have := (root_eq W hWpos _ _).mp h1
    rw [sub_zero] at this
    rw [← dvd_neg]; convert this using 1; ring
  · left
    exact (b_geom W hW2 k0 L).mp h

/-- The power-of-two case with `W = 2`. -/
theorem b_power_two (u b : ℤ) (hu : Even u) (hb : Odd b) (k0 : ℤ) (L : ℕ)
    (hz : ∑ k ∈ interval k0 L, root 2 ^ quad u b k = 0) : ((2 : ℕ) : ℤ) ∣ (L : ℤ) := by
  rw [← b_geom 2 le_rfl k0 L, ← hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [root_eq 2 two_pos]
  obtain ⟨r, hr⟩ := hu
  obtain ⟨b₁, hb₁⟩ := hb
  exact ⟨-(r*k^2 + b₁*k), by unfold quad; rw [hr, hb₁]; push_cast; ring⟩

theorem powerB (s : ℕ) (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u (2^s : ℕ) = 1 ∧ Odd b) ∨ (s = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hdW : ((2^s : ℕ) : ℤ) ∣ u*d + b - ((2^s / 2 : ℕ) : ℤ))
    (k0 : ℤ) (L : ℕ) (hz : twistedSum 1 u b (2^s) k0 L = 0) :
    ((2^s : ℕ) : ℤ) ∣ (L : ℤ) ∨ ((2^s : ℕ) : ℤ) ∣ dcentre k0 L - d := by
  rw [twisted_eq] at hz
  simp only [one_zpow, one_mul] at hz
  rcases hyp with ⟨hs, hu, hb⟩ | ⟨hs, hu, hb⟩
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    have hhalf : 2^(t+2) / 2 = 2^(t+1) := by
      rw [pow_succ 2 (t+1)]; exact Nat.mul_div_cancel _ two_pos
    rw [hhalf] at hdW
    exact b_power_even t u b hu hb d hdW k0 L hz
  · subst hs
    left
    exact b_power_two u b hu hb k0 L hz

end GaussVanishing
