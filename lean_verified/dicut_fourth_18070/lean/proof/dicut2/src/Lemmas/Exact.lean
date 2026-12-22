import Lemmas.Final
import Statements

/-!
# The partition max-cut of tournaments of odd order: proved targets

The definitions are those of `Lemmas/Defs.lean`, identical to the ones of the statement file.
-/

namespace TournamentPartition

/-- Upper bound (construction): for every odd order `n = 2k + 1 ≥ 3` there is a tournament `T`
with `P(T) ≤ (k² + E(k)) / 2`. -/
theorem P_upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * partitionNumber T ≤ k ^ 2 + E k :=
  upper_main k hk

/-- Lower bound: every tournament `T` of order `n = 2k + 1 ≥ 3` has
`P(T) ≥ (k² + E(k)) / 2`. -/
theorem P_lower (k : ℕ) (hk : 1 ≤ k) (T : Tournament (2 * k + 1)) :
    k ^ 2 + E k ≤ 2 * partitionNumber T :=
  lower_main k hk T

/-- The exact value: `2 P(2k + 1) = k² + E(k)` for every `k ≥ 1`. -/
theorem P_exact (k : ℕ) (hk : 1 ≤ k) :
    2 * minPartition (2 * k + 1) = k ^ 2 + E k :=
  exact_of_bounds k (upper_main k hk) (lower_main k hk)

/-- The exact value with natural-number division: `P(2k + 1) = (k² + E(k)) / 2`. -/
theorem P_exact_literal (k : ℕ) (hk : 1 ≤ k) :
    minPartition (2 * k + 1) = (k ^ 2 + E k) / 2 := by
  have := P_exact k hk
  omega

end TournamentPartition
