import Lemmas.Summary

/-!
# A checker for block summaries

`checkA k D a` verifies that no summary `(a, b, L, H)` with low block size `a` survives.
-/

namespace TournamentBisection

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The balanced bound in natural numbers. -/
def leastN (r A t : ℕ) : ℕ :=
  cond (Nat.beq r 0) 0 (A / r * t + (t + A % r - r))

theorem least_cast (r A t : ℕ) : least (r : ℤ) (A : ℤ) (t : ℤ) = (leastN r A t : ℤ) := by
  unfold least leastN
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hb : Nat.beq r 0 = false := by
      cases r with
      | zero => omega
      | succ n => rfl
    have hr' : (r : ℤ) ≠ 0 := by omega
    rw [hb, if_neg hr', cond_false]
    have h1 : (A : ℤ) / r = ((A / r : ℕ) : ℤ) := by push_cast; rfl
    have h2 := Nat.div_add_mod A r
    have h3 : (A : ℤ) = r * ((A / r : ℕ) : ℤ) + ((A % r : ℕ) : ℤ) := by exact_mod_cast h2.symm
    rw [h1]
    have h4 : (A : ℤ) - ((A / r : ℕ) : ℤ) * r = ((A % r : ℕ) : ℤ) := by linarith
    rw [h4]
    generalize A / r = v
    generalize A % r = u
    rcases le_total r (t + u) with h | h
    · rw [max_eq_right (by omega)]
      push_cast [h]
      ring
    · rw [max_eq_left (by omega), Nat.sub_eq_zero_of_le h]
      push_cast
      ring

theorem least_shift (r A c t : ℤ) (hr : r ≠ 0) :
    least r (A + c * r) t = least r A t + c * t := by
  unfold least
  rw [if_neg hr, if_neg hr, Int.add_mul_ediv_right A c hr]
  have : A + c * r - (A / r + c) * r = A - A / r * r := by ring
  rw [this]
  ring

theorem least_mid (m N t : ℕ) (M k : ℤ) (hN : (N : ℤ) = M + k * m) (ht : t ≤ m) :
    least (m : ℤ) M t = (leastN m N t : ℤ) - k * t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have ht0 : t = 0 := by omega
    subst ht0
    simp [least, leastN]
  · rw [← least_cast, hN, least_shift _ _ _ _ (by omega)]
    ring

/-- The index `(q, i)` with `t = k + i - s - 2 q` excludes the summary `(a, b, L, H)`. -/
def exclT (k D a b L H s q t : ℕ) : Bool :=
  Nat.ble (t + a + b) (2 * k + 1) &&
  (Nat.ble L ((2 * k + 1 - 2 * b) * k + H) &&
   Nat.blt (2 * (leastN a L (s + q) + leastN b H (b - q)
      + leastN (2 * k + 1 - a - b) ((2 * k + 1 - 2 * b) * k + H - L) t) + D)
     (k + 2 * s * k + 2 * H + 2 * t * k))

def exclAt (k D a b L H s q i : ℕ) : Bool :=
  Nat.ble (s + 2 * q) (k + i) && exclT k D a b L H s q (k + i - (s + 2 * q))

def excl (k D a b L H : ℕ) : Bool :=
  (List.range (b + 1)).any fun q' => (List.range 2).any fun i =>
    exclAt k D a b L H ((a - b - 1) / 2) (b - q') i

def checkAB (k D a b : ℕ) : Bool :=
  (List.range (a * D + 1 - a * (a - 1) / 2)).all fun L' =>
    (List.range (b * D + 1 - b * (b - 1) / 2)).all fun H' =>
      excl k D a b (a * (a - 1) / 2 + L') (b * (b - 1) / 2 + H')

def checkA (k D a : ℕ) : Bool :=
  (List.range a).all fun b => (a - b) % 2 == 0 || checkAB k D a b

def checkOrder (k D : ℕ) : Bool :=
  (List.range (2 * D + 1)).all fun a' => checkA k D (a' + 1)

theorem checkOrder_spec {k D : ℕ} (h : checkOrder k D = true) (a : ℕ) (h1 : 1 ≤ a)
    (h2 : a ≤ 2 * D + 1) : checkA k D a = true := by
  unfold checkOrder at h
  rw [List.all_eq_true] at h
  have := h (a - 1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel h1] at this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem blocks_excl {k D : ℕ} {z : ι → ℤ} (hc : Cex k (D : ℤ) z) (hb : Blocks k (D : ℤ) z)
    (hchk : ∀ a, 1 ≤ a → a ≤ 2 * D + 1 → checkA k D a = true) : False := by
  obtain ⟨L, J, s, hdisj, hcard, hlow, hhigh, hX⟩ := hb
  have ha2 : L.card ≤ 2 * D + 1 := by
    have := block_card_le (Int.natCast_nonneg D) hc L hlow
    exact_mod_cast this
  -- the summaries
  have hL1 := hc.lo L
  have hH1 := hc.hi J
  have hL2 : ∑ v ∈ L, ((k : ℤ) + z v) ≤ L.card * (D : ℤ) := by
    have := sum_le_card_nsmul L (fun v => (k : ℤ) + z v) (D : ℤ)
      (fun v hv => by have := hlow v hv; linarith)
    rwa [nsmul_eq_mul] at this
  have hH2 : ∑ v ∈ J, ((k : ℤ) - z v) ≤ J.card * (D : ℤ) := by
    have := sum_le_card_nsmul J (fun v => (k : ℤ) - z v) (D : ℤ)
      (fun v hv => by have := hhigh v hv; linarith)
    rwa [nsmul_eq_mul] at this
  obtain ⟨L0, hL0⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hL1)
  obtain ⟨H0, hH0⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hH1)
  rw [hL0] at hL1 hL2
  rw [hH0] at hH1 hH2
  rw [Nat.choose_two_right] at hL1 hH1
  have hL1' : L.card * (L.card - 1) / 2 ≤ L0 := by exact_mod_cast hL1
  have hL2' : L0 ≤ L.card * D := by exact_mod_cast hL2
  have hH1' : J.card * (J.card - 1) / 2 ≤ H0 := by exact_mod_cast hH1
  have hH2' : H0 ≤ J.card * D := by exact_mod_cast hH2
  -- read the checker
  have h1 := hchk L.card (by omega) ha2
  unfold checkA at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 J.card (List.mem_range.mpr (by omega))
  have hodd : ((L.card - J.card) % 2 == 0) = false := by
    have : (L.card - J.card) % 2 = 1 := by omega
    rw [this]; rfl
  rw [hodd, Bool.false_or] at h2
  unfold checkAB at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 (L0 - L.card * (L.card - 1) / 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h3
  have h4 := h3 (H0 - J.card * (J.card - 1) / 2) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' hL1', Nat.add_sub_cancel' hH1'] at h4
  unfold excl at h4
  rw [List.any_eq_true] at h4
  obtain ⟨q', hq', h5⟩ := h4
  rw [List.any_eq_true] at h5
  obtain ⟨i, hi, h6⟩ := h5
  rw [List.mem_range] at hq' hi
  have hs : (L.card - J.card - 1) / 2 = s := by omega
  rw [hs] at h6
  obtain ⟨q, hq⟩ : ∃ q, q = J.card - q' := ⟨_, rfl⟩
  rw [← hq] at h6
  unfold exclAt at h6
  rw [Bool.and_eq_true, Nat.ble_eq] at h6
  obtain ⟨c1, h7⟩ := h6
  obtain ⟨t, ht⟩ : ∃ t, t = k + i - (s + 2 * q) := ⟨_, rfl⟩
  rw [← ht] at h7
  unfold exclT at h7
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.blt_eq] at h7
  obtain ⟨c2, c3, c4⟩ := h7
  have hb := blocks_bound hc L J s hdisj hcard hX q i t (by omega) (by omega) (by omega)
    (by omega)
  rw [hL0, hH0] at hb
  have e1 : (s : ℤ) + q = ((s + q : ℕ) : ℤ) := by push_cast; ring
  have e2 : (J.card : ℤ) - q = ((J.card - q : ℕ) : ℤ) := by omega
  have e3 : (2 * k + 1 : ℤ) - L.card - J.card = ((2 * k + 1 - L.card - J.card : ℕ) : ℤ) := by
    omega
  have hN : (((2 * k + 1 - 2 * J.card) * k + H0 - L0 : ℕ) : ℤ)
      = (((L.card : ℤ) - J.card) * k - L0 + H0)
        + (k : ℤ) * ((2 * k + 1 - L.card - J.card : ℕ) : ℤ) := by
    rw [Nat.cast_sub c3, ← e3]
    have : 2 * J.card ≤ 2 * k + 1 := by omega
    push_cast [this]
    ring
  rw [e1, e2, e3, least_cast, least_cast, least_mid _ _ t _ (k : ℤ) hN (by omega)] at hb
  have c4' : (2 * ((leastN L.card L0 (s + q) : ℤ) + leastN J.card H0 (J.card - q)
      + leastN (2 * k + 1 - L.card - J.card) ((2 * k + 1 - 2 * J.card) * k + H0 - L0) t) + D)
      < (k + 2 * s * k + 2 * H0 + 2 * t * k : ℤ) := by exact_mod_cast c4
  linarith

/-- No centred score vector of a counterexample exists when the checker succeeds. -/
theorem no_cex_of_check {k D : ℕ} (hkD : 2 * D < k)
    (hchk : ∀ a, 1 ≤ a → a ≤ 2 * D + 1 → checkA k D a = true) (z : ι → ℤ)
    (hc : Cex k (D : ℤ) z) : False := by
  rcases core_blocks (Int.natCast_nonneg D) (by exact_mod_cast hkD) hc with hb | hb
  · exact blocks_excl hc hb hchk
  · exact blocks_excl hc.neg hb hchk

/-- The lower bound for one order, from the checker. -/
theorem lower_of_check {k D c : ℕ} (hC : C (2 * k + 1) ≤ c) (hpar : (c + k) % 2 = 1)
    (hcD : c ≤ D + 3) (hkD : 2 * D < k)
    (hchk : ∀ a, 1 ≤ a → a ≤ 2 * D + 1 → checkA k D a = true) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  by_contra hcon
  have hall : ∀ X : Finset (Fin (2 * k + 1)), X.card = k →
      (k : ℤ) - (D : ℤ) ≤ 2 * |scoreSum T k X| := by
    intro X hX
    by_contra hlt
    have : k ^ 2 + c ≤ 2 * bisectionNumber T + 1 := by
      apply lower_of_exists T c
      refine ⟨X, hX, ?_⟩
      generalize |scoreSum T k X| = S at hlt ⊢
      omega
    omega
  exact no_cex_of_check hkD hchk _ (cex_of_tournament T (D : ℤ) hall)

end TournamentBisection
