import Mathlib

/-!
# Bisections of tournaments of odd order

Source of the definitions: K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, *Maximum cuts of
tournaments*, arXiv:2612.18070v1, Section 1.

* A tournament is an orientation of a complete graph.
* For a vertex set `X`, `𝒞_T(X) = min {e(X, V ∖ X), e(V ∖ X, X)}`, where `e(A, B)` is the number
  of arcs from `A` to `B`.
* `ℬ(T) = max {𝒞_T(X) : X ⊆ V(T), |X| = ⌊n/2⌋}`.
* `ℬ(n)` is the minimum of `ℬ(T)` over all tournaments `T` of order `n`.

Statement to be proved: for every odd `n = 2k + 1 ≥ 3`,
`ℬ(n) = (k² + C(n) − 1) / 2`, where `C(n)` is the minimum of `(x + y + |n − x y|) / 2` over all
pairs of positive odd integers `x, y`.

All targets below are written without subtraction and without division on the value: the
equation `ℬ = (k² + C − 1) / 2` is stated as `2 ℬ + 1 = k² + C`, which also says that
`k² + C − 1` is even and nonnegative. The only division left is the one inside `C`, where
`x + y + |n − x y|` is even because `n`, `x`, `y` are odd.
-/

namespace TournamentBisection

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

/-- `ℬ(T)`: the maximum of `𝒞_T(X)` over all vertex sets `X` with `|X| = ⌊n/2⌋`. -/
noncomputable def bisectionNumber (T : Tournament n) : ℕ :=
  (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))).sup (cutValue T)

/-- `ℬ(n)`: the minimum of `ℬ(T)` over all tournaments `T` on `n` vertices. -/
noncomputable def minBisection (n : ℕ) : ℕ :=
  sInf (Set.range (bisectionNumber : Tournament n → ℕ))

/-- `C(n)`: the minimum of `(x + y + |n − x y|) / 2` over all pairs of positive odd integers
`x, y` (an odd natural number is positive). -/
noncomputable def C (n : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ x y : ℕ, Odd x ∧ Odd y ∧
    c = (x + y + Int.natAbs ((n : ℤ) - (x : ℤ) * (y : ℤ))) / 2}

/-- Upper bound (construction): for every odd order `n = 2k + 1 ≥ 3` there is a tournament `T`
with `ℬ(T) ≤ (k² + C(n) − 1) / 2`. -/
theorem T_upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + C (2 * k + 1) := by
  sorry

/-- Lower bound, large case: if `k > 4 D` with `D = C(n) − 3` (computed in `ℤ`), then every
tournament `T` of order `n = 2k + 1` has `ℬ(T) ≥ (k² + C(n) − 1) / 2`. -/
theorem T_lower_large (k : ℕ) (hk : 1 ≤ k)
    (hD : 4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ)) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  sorry

/-- Lower bound for the seven residual orders `n = 23, 29, 31, 33, 39, 41, 71`
(`k = 11, 14, 15, 16, 19, 20, 35`). -/
theorem T_residual (k : ℕ) (hk : k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ))
    (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  sorry

/-- Lower bound for the small orders: odd `3 ≤ n ≤ 21` (`1 ≤ k ≤ 10`). -/
theorem T_small (k : ℕ) (hk : 1 ≤ k) (hk10 : k ≤ 10) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  sorry

/-- Lower bound for every odd order `n = 2k + 1 ≥ 3`. -/
theorem T_lower (k : ℕ) (hk : 1 ≤ k) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  sorry

/-- Exact value: for every odd `n = 2k + 1 ≥ 3`, `ℬ(n) = (k² + C(n) − 1) / 2`, stated as
`2 ℬ(n) + 1 = k² + C(n)`. -/
theorem T_exact (k : ℕ) (hk : 1 ≤ k) :
    2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1) := by
  sorry

/-- The exact value in the literal form of the claim, with natural-number subtraction and
division. It follows from `T_exact`. -/
theorem T_exact_literal (k : ℕ) (hk : 1 ≤ k) :
    minBisection (2 * k + 1) = (k ^ 2 + C (2 * k + 1) - 1) / 2 := by
  sorry

end TournamentBisection
