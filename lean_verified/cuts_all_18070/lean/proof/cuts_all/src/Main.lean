import Lemmas.Upper
import Lemmas.LowerLarge
import Lemmas.Small
import Lemmas.Exact

/-!
# Bisections of tournaments of odd order: proved targets

The definitions are those of `Lemmas/Defs.lean`, identical to the ones of the statement file.
-/

namespace TournamentBisection

/-- Upper bound (construction): for every odd order `n = 2k + 1 ≥ 3` there is a tournament `T`
with `ℬ(T) ≤ (k² + C(n) − 1) / 2`. -/
theorem T_upper (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + C (2 * k + 1) :=
  upper_main k hk

/-- Lower bound, large case: if `k > 4 D` with `D = C(n) − 3` (computed in `ℤ`), then every
tournament `T` of order `n = 2k + 1` has `ℬ(T) ≥ (k² + C(n) − 1) / 2`. -/
theorem T_lower_large (k : ℕ) (hk : 1 ≤ k)
    (hD : 4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ)) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_large_main k hk hD T

/-- Lower bound for the seven residual orders `n = 23, 29, 31, 33, 39, 41, 71`
(`k = 11, 14, 15, 16, 19, 20, 35`). -/
theorem T_residual (k : ℕ) (hk : k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ))
    (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 :=
  residual_main k hk T

/-- Lower bound for the small orders: odd `3 ≤ n ≤ 21` (`1 ≤ k ≤ 10`). -/
theorem T_small (k : ℕ) (hk : 1 ≤ k) (hk10 : k ≤ 10) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 :=
  small_main k hk hk10 T

/-- Lower bound for every odd order `n = 2k + 1 ≥ 3`. -/
theorem T_lower (k : ℕ) (hk : 1 ≤ k) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_main k hk T

/-- Exact value: for every odd `n = 2k + 1 ≥ 3`, `ℬ(n) = (k² + C(n) − 1) / 2`, stated as
`2 ℬ(n) + 1 = k² + C(n)`. -/
theorem T_exact (k : ℕ) (hk : 1 ≤ k) :
    2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1) :=
  exact_main k hk

/-- The exact value in the literal form of the claim, with natural-number subtraction and
division. It follows from `T_exact`. -/
theorem T_exact_literal (k : ℕ) (hk : 1 ≤ k) :
    minBisection (2 * k + 1) = (k ^ 2 + C (2 * k + 1) - 1) / 2 :=
  literal_of_exact k (exact_main k hk)

end TournamentBisection
