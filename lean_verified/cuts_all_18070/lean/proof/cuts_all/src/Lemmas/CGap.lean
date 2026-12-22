import Lemmas.Arith

/-!
# `k > 4 (C(2k+1) − 3)` outside the residual orders

For `k ≥ 84` this follows from `C(2k+1) ≤ 3r + 4` with `2r² + 2r ≤ k` and `r ≥ 6`; for
`11 ≤ k < 84` an explicit odd pair is found by a kernel `decide` over a bounded range.
-/

namespace TournamentBisection

/-- Cost of the pair `(2u+1, 2v+1)` at `n = 2k+1`, in natural-number form. -/
def costN (k u v : ℕ) : ℕ :=
  u + v + 1 + ((k - (u + v + 2 * u * v)) + ((u + v + 2 * u * v) - k))

theorem C_le_costN (k u v : ℕ) : C (2 * k + 1) ≤ costN k u v := by
  have h := C_le_cost k u v
  have e : Int.natAbs ((k : ℤ) - u - v - 2 * u * v)
      = (k - (u + v + 2 * u * v)) + ((u + v + 2 * u * v) - k) := by
    have hw : ((k : ℤ) - u - v - 2 * u * v) = (k : ℤ) - ((u + v + 2 * u * v : ℕ) : ℤ) := by
      push_cast; ring
    rw [hw]
    generalize u + v + 2 * u * v = w
    rcases Int.natAbs_eq ((k : ℤ) - (w : ℤ)) with h1 | h1 <;>
      generalize ((k : ℤ) - (w : ℤ)).natAbs = N at h1 ⊢ <;> omega
  unfold costN
  omega

theorem C_le_root (k : ℕ) : ∃ r : ℕ, 2 * k + 1 < (2 * r + 3) ^ 2 ∧
    2 * (r : ℤ) * r + 2 * r ≤ k ∧ (C (2 * k + 1) : ℤ) ≤ 3 * r + 4 := by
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
  refine ⟨r, hR2, by nlinarith, ?_⟩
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
  have hE0 : 0 ≤ E := by nlinarith
  have hE1 : E ≤ 4 * r + 3 := by nlinarith
  rcases le_or_gt E r with h1 | h1
  · rw [abs_of_nonneg hE0] at p00; linarith
  rcases le_or_gt E (2 * r + 1) with h2 | h2
  · rw [abs_of_nonpos (by linarith : E - 2 * r - 1 ≤ 0)] at p01; linarith
  rcases le_or_gt E (3 * r + 2) with h3 | h3
  · rw [abs_of_nonneg (by linarith : 0 ≤ E - 2 * r - 1)] at p01; linarith
  · rw [abs_of_nonpos (by linarith : E - 4 * r - 4 ≤ 0)] at p11; linarith

/-- Some pair `(2u+1, 2v+1)` with `u, v < 10` certifies `4 (C − 3) < k`. -/
def GoodK (k : ℕ) : Prop := ∃ u, u < 10 ∧ ∃ v, v < 10 ∧ 4 * costN k u v < k + 12

instance : DecidablePred GoodK := fun k => by unfold GoodK; infer_instance

/-- The residual orders `k ∈ {11, 14, 15, 16, 19, 20, 35}`. -/
def Resid (k : ℕ) : Prop := k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 19 ∨ k = 20 ∨ k = 35

instance : DecidablePred Resid := fun k => by unfold Resid; infer_instance

/-- Explicit pairs for `11 ≤ k < 84` outside the residual orders (kernel `decide`). -/
theorem gap_table : ∀ k, k < 84 → 11 ≤ k → ¬ Resid k → GoodK k := by
  decide

theorem C_gap_of_not_listed (k : ℕ) (hk : 11 ≤ k)
    (hres : k ∉ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ)) :
    4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ) := by
  rcases Nat.lt_or_ge k 84 with hsmall | hlarge
  · have hres' : ¬ Resid k := by
      simpa only [Resid, Finset.mem_insert, Finset.mem_singleton] using hres
    obtain ⟨u, -, v, -, h⟩ := gap_table k hsmall hk hres'
    have hC := C_le_costN k u v
    have : 4 * C (2 * k + 1) < k + 12 := by omega
    have : (4 * C (2 * k + 1) : ℤ) < k + 12 := by exact_mod_cast this
    linarith
  · obtain ⟨r, hR2, hrk, hC⟩ := C_le_root k
    have hr6 : 6 ≤ r := by
      by_contra h
      push Not at h
      have : (2 * r + 3) ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hr6z : (6 : ℤ) ≤ r := by exact_mod_cast hr6
    nlinarith

end TournamentBisection
