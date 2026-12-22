import Lemmas.Defs

namespace TournamentPartition

/-- `κ(k) = (k/4)^(1/3)`, a real number. -/
noncomputable def kappa (k : ℕ) : ℝ := ((k : ℝ) / 4) ^ ((1 : ℝ) / 3)

/-- The first four terms of `P(n)` for `n = 2k + 1`, as a real number:
`n²/8 − n/4 + 1/8 + (3/8)(n−1)^(2/3) − (1/4)(n−1)^(1/3)`. -/
noncomputable def fourTerms (k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) ^ 2 / 8 - ((2 * k + 1 : ℕ) : ℝ) / 4 + 1 / 8
    + 3 / 8 * ((2 * k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - 1 / 4 * ((2 * k : ℕ) : ℝ) ^ ((1 : ℝ) / 3)

end TournamentPartition
