# Statement Fidelity Report — `Challenge.lean` (Fourth-Order Term of `P(n)`)

- **Timestamp (UTC)**: 2026-12-20 08:38:44Z
- **Verdict**: **FAITHFUL**
- **Issues found**: None (0 blocking, 0 minor, 0 notes).

---

## 1. Definitions vs Locked File and Source
- `diff -u` against the earlier locked `Challenge.lean` confirms that `Tournament`, `arcsFrom`, `cutValue`, `partitionNumber`, `minPartition`, and `E` (lines 27–60) are **byte-identical**.
- They match arXiv:2612.18070v1 (`main.tex`, lines 572–580 and 646–647): `Tournament n` models a tournament on `Fin n` (irreflexive, asymmetric, total); `arcsFrom` counts directed arcs from `X` to `Y`; `cutValue` is `min(e_T(X, X^c), e_T(X^c, X))`; `partitionNumber` maximizes `cutValue` over all subsets `X ⊆ Fin n`; `minPartition` minimizes `partitionNumber` over all `Tournament n`; and `E k` is `min_{s, t ∈ ℕ} (s^2 + t + |k - 2st - s - t|)`.

## 2. Coercions, Exponents, Bases, and Precedence (`kappa`, `fourTerms`)
- `kappa (k : ℕ) : ℝ := ((k : ℝ) / 4) ^ ((1 : ℝ) / 3)`:
  - Base `(k : ℝ) / 4 ≥ 0` in `ℝ`.
  - Exponent `(1 : ℝ) / 3` is real division (`ℝ`), invoking `Real.rpow` (not natural-number division).
- `E_gt`: `3 * kappa k ^ 2 - kappa k - 1 / 3 < (E k : ℝ)`:
  - `^ 2` is integer squaring on `ℝ`, binding tighter than `*`; `1 / 3` is in `ℝ`.
- `E_le`: `(E k : ℝ) ≤ 3 * kappa k ^ 2 - kappa k + 268 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)`:
  - Base `((2 * k + 1 : ℕ) : ℝ) ≥ 1` in `ℝ`; exponent `((1 : ℝ) / 4)` is real division (`Real.rpow`); `^` binds tighter than `*`.
- `fourTerms (k : ℕ) : ℝ`:
  - `((2 * k + 1 : ℕ) : ℝ) ^ 2 / 8 - ((2 * k + 1 : ℕ) : ℝ) / 4 + 1 / 8 + 3 / 8 * ((2 * k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - 1 / 4 * ((2 * k : ℕ) : ℝ) ^ ((1 : ℝ) / 3)`.
  - `n - 1` is written as `((2 * k : ℕ) : ℝ)` with no truncated natural subtraction; all `Real.rpow` bases are nonnegative; all exponents `(2 : ℝ) / 3`, `(1 : ℝ) / 3` are real divisions; operator precedence matches `(n^2)/8 - n/4 + 1/8 + (3/8)(n - 1)^(2/3) - (1/4)(n - 1)^(1/3)`.
- Algebraic identity verified: for `n = 2k + 1` and `κ = (k/4)^(1/3)`, `fourTerms k = k^2 / 2 + (3 κ^2 - κ) / 2`.

## 3. Hypotheses, Non-Vacuity, and Junk Values
- `hk : 1 ≤ k` (in `E_gt`, `P_fourth_order_lower`) corresponds exactly to odd `n = 2k + 1 ≥ 3`. Non-vacuous.
- `hk : 64 ^ 3 ≤ 2 * k + 1` (in `E_le`, `P_fourth_order_upper`) is in `ℕ` (`k ≥ 131072`, `n ≥ 262145`, i.e. `c = n^(1/3) ≥ 64`). Non-vacuous.
- `E k` takes `sInf` of a nonempty subset of `ℕ` (witness `s = t = 0`, giving `k`), and `minPartition (2 * k + 1)` takes `sInf` of a nonempty range in `ℕ` (the transitive tournament witnesses `Nonempty (Tournament (2 * k + 1))`), so neither can evaluate to a junk value.
- `challenge_elab.log` confirms clean elaboration (`rc=0`) with only the expected four `sorry` warnings.

## 4. Alignment of the Four Theorems and Constants
- Using `2 P(2k + 1) = k^2 + E(k)` and `fourTerms k = k^2 / 2 + (3 κ^2 - κ) / 2`:
  - `E_gt` (`-1/3`) divides by 2 and adds `k^2 / 2` to give `P_fourth_order_lower` (`-1/6`).
  - `E_le` (`+268 n^(1/4)`) divides by 2 and adds `k^2 / 2` to give `P_fourth_order_upper` (`+134 n^(1/4)`).
- Together, the four theorems faithfully state (a), (b), and (c) from `INDEX.md` with no gap and nothing weakened.

## 5. Independent Numerical Evaluation (`check_numeric.py`, `check_numeric.log`)
Exact `E(k)` by direct minimum and `P(n) = (k^2 + E(k)) / 2` evaluated at 50-digit precision:

| `k` | `n` | `E(k)` | `P(n)` | `E_gt` LHS | `E_gt` slack | `P_lo` slack | `E_le` RHS | `E_le` slack | `P_up` slack |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 1 | 1 | 0.2272569 | 0.7727431 | 0.3863715 | — | — | — |
| 2 | 5 | 2 | 3 | 0.7628477 | 1.2371523 | 0.6185761 | — | — | — |
| 3 | 7 | 3 | 6 | 1.2345518 | 1.7654482 | 0.8827241 | — | — | — |
| 10 | 21 | 4 | 52 | 3.8355051 | 0.1644949 | 0.0822474 | — | — | — |
| 131072 | 262145 | 3040 | 8589936112 | 3039.66667 | 0.3333333 | 0.1666667 | 9104.1535 | 6064.1535 | 3032.0768 |
| 131586 | 263173 | 3054 | 8657439225 | 3047.65090 | 6.3490982 | 3.1745491 | 9118.0742 | 6064.0742 | 3032.0371 |

All inequalities hold with non-trivial positive slacks (`E_gt` slack as tight as `0.1645` at `k = 10` and exact `1/3` at `k = 131072`).
