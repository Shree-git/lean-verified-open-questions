import Lemmas.Assembly
import Lemmas.LowerLarge
import Lemmas.CGap
import Lemmas.Small

/-!
# The lower bound for all odd orders and the exact value
-/

namespace TournamentBisection

/-- Lower bound for every odd order `n = 2k + 1 ≥ 3`. -/
theorem lower_main (k : ℕ) (hk : 1 ≤ k) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_assembly (fun k hk hD => lower_large_main k hk hD) residual_main small_main
    C_gap_of_not_listed k hk T

/-- The exact value. -/
theorem exact_main (k : ℕ) (hk : 1 ≤ k) :
    2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1) :=
  exact_of_bounds k (upper_main k hk) (lower_main k hk)

end TournamentBisection
