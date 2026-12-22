import Mathlib

/-!
# The partition max-cut of tournaments of odd order

Source of the definitions: K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, *Maximum cuts of
tournaments*, arXiv:2612.18070v1, Section 1.

* A tournament is an orientation of a complete graph.
* For a vertex set `X`, `𝒞_T(X) = min {e(X, V ∖ X), e(V ∖ X, X)}`, where `e(A, B)` is the number
  of arcs from `A` to `B`.
* `P(T) = max {𝒞_T(X) : X ⊆ V(T)}` (no restriction on the size of `X`).
* `P(n)` is the minimum of `P(T)` over all tournaments `T` of order `n`.

Statement to be proved: for every odd `n = 2k + 1 ≥ 3`, `P(n) = (k² + E(k)) / 2`, where
`E(k)` is the minimum of `s² + t + |k − 2st − s − t|` over all natural numbers `s, t`.

The value is stated as `2 P = k² + E`, without subtraction and without division; this also says
that `k² + E` is even. The literal form with natural-number division is a separate theorem.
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

/-- Upper bound (construction): for every odd order `n = 2k + 1 ≥ 3` there is a tournament `T`
with `P(T) ≤ (k² + E(k)) / 2`. -/
theorem P_upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * partitionNumber T ≤ k ^ 2 + E k := by
  sorry

/-- Lower bound: every tournament `T` of order `n = 2k + 1 ≥ 3` has
`P(T) ≥ (k² + E(k)) / 2`. -/
theorem P_lower (k : ℕ) (hk : 1 ≤ k) (T : Tournament (2 * k + 1)) :
    k ^ 2 + E k ≤ 2 * partitionNumber T := by
  sorry

/-- The exact value: `2 P(2k + 1) = k² + E(k)` for every `k ≥ 1`. -/
theorem P_exact (k : ℕ) (hk : 1 ≤ k) :
    2 * minPartition (2 * k + 1) = k ^ 2 + E k := by
  sorry

/-- The exact value with natural-number division: `P(2k + 1) = (k² + E(k)) / 2`. -/
theorem P_exact_literal (k : ℕ) (hk : 1 ≤ k) :
    minPartition (2 * k + 1) = (k ^ 2 + E k) / 2 := by
  sorry

end TournamentPartition
