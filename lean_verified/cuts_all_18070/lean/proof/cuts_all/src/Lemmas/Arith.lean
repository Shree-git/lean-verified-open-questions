import Lemmas.Upper

/-!
# Arithmetic of `C(n)` used by the lower bound

* `cost_eq`: the pair `(2u+1, 2v+1)` costs `u + v + 1 + |k − u − v − 2uv|` at `n = 2k+1`;
* `C_parity`: `C(2k+1) ≡ k + 1 (mod 2)`;
* `C_ge_three`: `C(2k+1) ≥ 3` for `k ≥ 2`;
* `C_sq_bound`: `C² − 2C − 2 ≤ 5k`, i.e. `(D+1)² ≤ 5k − 2D` for `D = C − 3`;
* `pair_contra`: no odd pair `(2s+1, 2t+1)` has `s + t + |k − s − t − 2st| ≤ C − 3`.
-/

namespace TournamentBisection

theorem cost_eq (k u v : ℕ) :
    (2 * u + 1 + (2 * v + 1) +
        Int.natAbs (((2 * k + 1 : ℕ) : ℤ) - ((2 * u + 1 : ℕ) : ℤ) * ((2 * v + 1 : ℕ) : ℤ))) / 2
      = u + v + 1 + Int.natAbs ((k : ℤ) - u - v - 2 * u * v) := by
  have h : ((2 * k + 1 : ℕ) : ℤ) - ((2 * u + 1 : ℕ) : ℤ) * ((2 * v + 1 : ℕ) : ℤ)
      = 2 * ((k : ℤ) - u - v - 2 * u * v) := by push_cast; ring
  rw [h, Int.natAbs_mul]
  simp only [Int.reduceAbs]
  omega

theorem C_eq_pair (k : ℕ) : ∃ u v : ℕ,
    C (2 * k + 1) = u + v + 1 + Int.natAbs ((k : ℤ) - u - v - 2 * u * v) := by
  obtain ⟨x, y, ⟨u, rfl⟩, ⟨v, rfl⟩, hC⟩ := C_mem (2 * k + 1)
  exact ⟨u, v, by rw [hC, cost_eq]⟩

theorem C_le_cost (k u v : ℕ) :
    C (2 * k + 1) ≤ u + v + 1 + Int.natAbs ((k : ℤ) - u - v - 2 * u * v) := by
  have h := C_le_pair (2 * k + 1) (2 * u + 1) (2 * v + 1) ⟨u, rfl⟩ ⟨v, rfl⟩
  rwa [cost_eq] at h

/-- Integer form of `C_le_cost`. -/
theorem C_le_cost_int (k u v : ℕ) :
    (C (2 * k + 1) : ℤ) ≤ u + v + 1 + |(k : ℤ) - u - v - 2 * u * v| := by
  have h := C_le_cost k u v
  have h2 : ((Int.natAbs ((k : ℤ) - u - v - 2 * u * v) : ℕ) : ℤ)
      = |(k : ℤ) - u - v - 2 * u * v| := Int.natCast_natAbs _
  have : ((C (2 * k + 1) : ℕ) : ℤ) ≤ ((u + v + 1 + Int.natAbs ((k : ℤ) - u - v - 2 * u * v) : ℕ) : ℤ) :=
    by exact_mod_cast h
  push_cast at this
  linarith

theorem C_parity (k : ℕ) : (C (2 * k + 1) + k) % 2 = 1 := by
  obtain ⟨u, v, hC⟩ := C_eq_pair k
  rw [hC]
  generalize hw : (k : ℤ) - u - v - 2 * u * v = w
  have hw' : w = (k : ℤ) - u - v - 2 * ((u * v : ℕ) : ℤ) := by rw [← hw]; push_cast; ring
  generalize (u * v : ℕ) = P at hw'
  rcases Int.natAbs_eq w with h | h <;> generalize w.natAbs = N at h ⊢ <;> omega

theorem one_le_C (k : ℕ) : 1 ≤ C (2 * k + 1) := by
  obtain ⟨u, v, hC⟩ := C_eq_pair k
  omega

theorem C_ge_three (k : ℕ) (hk : 2 ≤ k) : 3 ≤ C (2 * k + 1) := by
  obtain ⟨u, v, hC⟩ := C_eq_pair k
  rw [hC]
  by_cases huv : 2 ≤ u + v
  · omega
  · have hu : u ≤ 1 := by omega
    have hv : v ≤ 1 := by omega
    interval_cases u <;> interval_cases v <;> simp at huv ⊢ <;> omega

theorem sq_mono (c X K : ℤ) (h1 : 1 ≤ c) (h2 : c ≤ X) (h3 : X ^ 2 - 2 * X - 2 ≤ 5 * K) :
    c ^ 2 - 2 * c - 2 ≤ 5 * K := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℤ) ≤ X + c - 2 by linarith)]

/-- `(D + 1)² ≤ 5k − 2D` for `D = C(2k+1) − 3`, written as `C² − 2C − 2 ≤ 5k`. -/
theorem C_sq_bound (k : ℕ) :
    ((C (2 * k + 1) : ℤ)) ^ 2 - 2 * (C (2 * k + 1) : ℤ) - 2 ≤ 5 * (k : ℤ) := by
  -- an odd `2r+1` with `(2r+1)² ≤ 2k+1 < (2r+3)²`
  set q := Nat.sqrt (2 * k + 1) with hq
  have hq1 : q ^ 2 ≤ 2 * k + 1 := Nat.sqrt_le' _
  have hq2 : 2 * k + 1 < (q + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hqpos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq2; omega
    · exact h
  set r := (q - 1) / 2 with hr
  have hr1 : 2 * r + 1 ≤ q := by omega
  have hr2 : q + 1 ≤ 2 * r + 3 := by omega
  have hR1 : (2 * r + 1) ^ 2 ≤ 2 * k + 1 :=
    le_trans (Nat.pow_le_pow_left hr1 2) hq1
  have hR2 : 2 * k + 1 < (2 * r + 3) ^ 2 :=
    lt_of_lt_of_le hq2 (Nat.pow_le_pow_left hr2 2)
  have hR1z : ((2 * r + 1 : ℤ)) ^ 2 ≤ 2 * (k : ℤ) + 1 := by exact_mod_cast hR1
  have hR2z : 2 * (k : ℤ) + 1 < ((2 * r + 3 : ℤ)) ^ 2 := by exact_mod_cast hR2
  have hc1 : (1 : ℤ) ≤ (C (2 * k + 1) : ℤ) := by exact_mod_cast one_le_C k
  have p00 := C_le_cost_int k r r
  have p01 := C_le_cost_int k r (r + 1)
  have p11 := C_le_cost_int k (r + 1) (r + 1)
  push_cast at p00 p01 p11
  set c : ℤ := (C (2 * k + 1) : ℤ) with hc
  set E : ℤ := (k : ℤ) - 2 * (r : ℤ) * r - 2 * r with hE
  have e00 : (k : ℤ) - r - r - 2 * r * r = E := by rw [hE]; ring
  have e01 : (k : ℤ) - r - (r + 1) - 2 * r * (r + 1) = E - 2 * r - 1 := by rw [hE]; ring
  have e11 : (k : ℤ) - (r + 1) - (r + 1) - 2 * (r + 1) * (r + 1) = E - 4 * r - 4 := by
    rw [hE]; ring
  rw [e00] at p00
  rw [e01] at p01
  rw [e11] at p11
  have hkE : (k : ℤ) = E + 2 * (r : ℤ) * r + 2 * r := by rw [hE]; ring
  have hE0 : 0 ≤ E := by nlinarith
  have hE1 : E ≤ 4 * r + 3 := by nlinarith
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have fin : ∀ Y : ℤ, c ≤ Y → Y ^ 2 - 2 * Y - 2 ≤ 5 * (k : ℤ) →
      c ^ 2 - 2 * c - 2 ≤ 5 * (k : ℤ) := fun Y hY h => sq_mono c Y k hc1 hY h
  rcases le_or_gt E r with h1 | h1
  · rw [abs_of_nonneg hE0] at p00
    refine fin (3 * r + 1) (by linarith) ?_
    rw [hkE]; have hsq : (0 : ℤ) ≤ r * r := mul_self_nonneg _
    ring_nf; ring_nf at hsq; linarith
  rcases le_or_gt E (2 * r + 1) with h2 | h2
  · rw [abs_of_nonpos (by linarith : E - 2 * r - 1 ≤ 0)] at p01
    refine fin (3 * r + 2) (by linarith) ?_
    rw [hkE]; have hsq : (0 : ℤ) ≤ r * r := mul_self_nonneg _
    ring_nf; ring_nf at hsq; linarith
  rcases le_or_gt E (3 * r + 2) with h3 | h3
  · rw [abs_of_nonneg (by linarith : 0 ≤ E - 2 * r - 1)] at p01
    refine fin (3 * r + 3) (by linarith) ?_
    rw [hkE]; have hsq : (0 : ℤ) ≤ r * r := mul_self_nonneg _
    ring_nf; ring_nf at hsq; linarith
  · rw [abs_of_nonpos (by linarith : E - 4 * r - 4 ≤ 0)] at p11
    refine fin (3 * r + 4) (by linarith) ?_
    rw [hkE]; have hsq : (0 : ℤ) ≤ r * r := mul_self_nonneg _
    ring_nf; ring_nf at hsq; linarith

/-- The final contradiction of the order-statistic argument. -/
theorem pair_contra (k s t : ℕ)
    (h : (s : ℤ) + t + |(k : ℤ) - s - t - 2 * s * t| ≤ (C (2 * k + 1) : ℤ) - 3) : False := by
  have := C_le_cost_int k s t
  linarith

end TournamentBisection
