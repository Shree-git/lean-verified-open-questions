import Mathlib

/-!
# The fourth-order term of the partition max-cut of tournaments of odd order

Source of the definitions: K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, *Maximum cuts of
tournaments*, arXiv:2612.18070v1, Section 1. The source proves, for odd `n`,
`P(n) = n²/8 − n/4 + (3/8) n^(2/3) + O(n^(1/3))` and says: "It would also be interesting to
tighten the fourth-order term for P(n)."

The definitions `Tournament`, `arcsFrom`, `cutValue`, `partitionNumber`, `minPartition` and `E`
below are the definitions of the locked statement file of the exact formula
(`2 P(2k + 1) = k² + E(k)`), copied without change.

Statements to be proved. Put `κ = (k/4)^(1/3)` and `n = 2k + 1`.

* `E_gt`: `3κ² − κ − 1/3 < E(k)` for every `k ≥ 1`.
* `E_le`: `E(k) ≤ 3κ² − κ + 268 · n^(1/4)` for every `k` with `n ≥ 64³`.
* `P_fourth_order_lower`: for every `k ≥ 1`,
  `n²/8 − n/4 + 1/8 + (3/8)(n−1)^(2/3) − (1/4)(n−1)^(1/3) − 1/6 < P(n)`.
* `P_fourth_order_upper`: for every `k` with `n ≥ 64³`,
  `P(n) ≤ n²/8 − n/4 + 1/8 + (3/8)(n−1)^(2/3) − (1/4)(n−1)^(1/3) + 134 · n^(1/4)`.

All powers with a non-integer exponent are `Real.rpow` with a nonnegative real base.
-/

namespace TournamentPartition

/-- A tournament on the vertex set `Fin n`: `arc u v` means that the arc between `u` and `v` is
directed from `u` to `v`. There are no loops, and every pair of distinct vertices is joined by
exactly one arc. -/
structure Tournament (n : ℕ) where
  /-- `arc u v`: there is an arc from `u` to `v`. -/
  arc : Fin n → Fin n → Prop
  irrefl : ∀ v, ¬ arc v v
  asymm : ∀ u v, arc u v → ¬ arc v u
  total : ∀ u v, u ≠ v → arc u v ∨ arc v u

variable {n : ℕ}

/-- `e_T(X, Y)`: the number of arcs of `T` from a vertex of `X` to a vertex of `Y`. -/
noncomputable def arcsFrom (T : Tournament n) (X Y : Finset (Fin n)) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 ∈ X ∧ p.2 ∈ Y ∧ T.arc p.1 p.2}

/-- `𝒞_T(X)`: the smaller of the two numbers of arcs between `X` and its complement. -/
noncomputable def cutValue (T : Tournament n) (X : Finset (Fin n)) : ℕ :=
  min (arcsFrom T X Xᶜ) (arcsFrom T Xᶜ X)

/-- `P(T)`: the maximum of `𝒞_T(X)` over all vertex sets `X` (no size restriction). -/
noncomputable def partitionNumber (T : Tournament n) : ℕ :=
  (Finset.univ : Finset (Fin n)).powerset.sup (cutValue T)

/-- `P(n)`: the minimum of `P(T)` over all tournaments `T` on `n` vertices. -/
noncomputable def minPartition (n : ℕ) : ℕ :=
  sInf (Set.range (partitionNumber : Tournament n → ℕ))

/-- `E(k)`: the minimum of `s² + t + |k − 2st − s − t|` over all natural numbers `s, t`. -/
noncomputable def E (k : ℕ) : ℕ :=
  sInf {e : ℕ | ∃ s t : ℕ, e = s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t)}

/-- `κ(k) = (k/4)^(1/3)`, a real number. -/
noncomputable def kappa (k : ℕ) : ℝ := ((k : ℝ) / 4) ^ ((1 : ℝ) / 3)

/-- Lower bound for `E`: `3κ² − κ − 1/3 < E(k)` for every `k ≥ 1`. -/
theorem E_gt (k : ℕ) (hk : 1 ≤ k) :
    3 * kappa k ^ 2 - kappa k - 1 / 3 < (E k : ℝ) := by
  sorry

/-- Upper bound for `E`: `E(k) ≤ 3κ² − κ + 268 · (2k+1)^(1/4)` when `2k + 1 ≥ 64³`. -/
theorem E_le (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (E k : ℝ) ≤ 3 * kappa k ^ 2 - kappa k + 268 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  sorry

/-- The first four terms of `P(n)` for `n = 2k + 1`, as a real number:
`n²/8 − n/4 + 1/8 + (3/8)(n−1)^(2/3) − (1/4)(n−1)^(1/3)`. -/
noncomputable def fourTerms (k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) ^ 2 / 8 - ((2 * k + 1 : ℕ) : ℝ) / 4 + 1 / 8
    + 3 / 8 * ((2 * k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - 1 / 4 * ((2 * k : ℕ) : ℝ) ^ ((1 : ℝ) / 3)

/-- Lower side of the fourth-order expansion: `fourTerms − 1/6 < P(2k + 1)` for every `k ≥ 1`. -/
theorem P_fourth_order_lower (k : ℕ) (hk : 1 ≤ k) :
    fourTerms k - 1 / 6 < (minPartition (2 * k + 1) : ℝ) := by
  sorry

/-- Upper side of the fourth-order expansion: `P(2k + 1) ≤ fourTerms + 134 · (2k+1)^(1/4)` when
`2k + 1 ≥ 64³`. -/
theorem P_fourth_order_upper (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (minPartition (2 * k + 1) : ℝ)
      ≤ fourTerms k + 134 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  sorry

set_option pp.coercions true
set_option pp.coercions.types true
set_option pp.numericTypes true
#print kappa
#print fourTerms
#check @E_gt
#check @E_le
#check @P_fourth_order_lower
#check @P_fourth_order_upper
example : ((1 : ℝ) / 3) = (1/3 : ℝ) := rfl
end TournamentPartition
