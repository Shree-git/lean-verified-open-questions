# Fidelity Review Report: `Challenge.lean`

- **File**: `Challenge.lean` (`sha256: 12c1e43b4a938f4ae202e723b76183ce2eacb80c39cb03ef00541263c8ad56fe`, verified exact match)
- **Source checked against**: K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, *Maximum cuts of tournaments*, `arXiv:2612.18070v1`, `main.tex` lines 517–518, 523, 527, 559, 579–581, 647
- **Verdict**: **FAITHFUL**

---

## Compilation Status

- `brute.cpp` was compiled (`g++ -std=c++17 -O2`) and executed, confirming `B(3) = 1`, `B(5) = 3`, `B(7) = 6`, and `2B + 1 = k^2 + C` for all three orders directly from the definitions in `Challenge.lean`.
- `Challenge.lean` and `Sanity.lean` were **not** compiled in Lean here because no prebuilt Mathlib `.olean` cache matching `leanprover/lean4:v4.33.1` / rev `0df444a360eaa60ab8c11dca51a86af692955474` was set up in our clean review workspace (only the `leanprover/lean4:v4.33.1` toolchain is present). All type signatures, API usages, and semantics were audited statically.

---

## (1) Audit of Definitions Against `main.tex`

| Definition (`Challenge.lean`) | Source (`main.tex`) | Status & Audit |
|---|---|---|
| `Tournament (n : ℕ)` (lines 30–35) | lines 523, 559 ("orientations of complete graphs") | **FAITHFUL.** `arc : Fin n → Fin n → Prop` with `irrefl`, `asymm`, `total` (`u ≠ v → arc u v ∨ arc v u`) ensures no loops and exactly one directed arc per unordered pair of distinct vertices on the canonical `n`-vertex set `Fin n`. (`irrefl` is implied by `asymm`, harmlessly explicit.) Nonempty for every `n : ℕ` via `u < v` (`Sanity.lean:24–28`). |
| `arcsFrom` (lines 40–41) | lines 517–518 (\(e_D(X, Y)\)) | **FAITHFUL.** `Set.ncard {p : Fin n × Fin n \| p.1 ∈ X ∧ p.2 ∈ Y ∧ T.arc p.1 p.2}`. Because `Fin n × Fin n` is finite, every subset is finite and `Set.ncard` never returns the infinite-set junk value `0`. |
| `cutValue` (lines 44–45) | line 527 (\(\mathcal{C}_D(X) = \min\{e_D(X, V \setminus X), e_D(V \setminus X, X)\}\)) | **FAITHFUL.** `min (arcsFrom T X Xᶜ) (arcsFrom T Xᶜ X)`; on `Finset (Fin n)`, `Xᶜ = Finset.univ \ X`, disjoint from `X`. |
| `bisectionNumber` (lines 48–49) | line 579 (\(\mathcal{B}(T) = \max\{\mathcal{C}_T(X) : X \subseteq V(T), |X| = \lfloor n/2 \rfloor\}\)) | **FAITHFUL.** `Finset.powersetCard (n / 2) Finset.univ` is always nonempty (`n / 2 ≤ n`), and for `n = 2 * k + 1`, natural division gives `(2 * k + 1) / 2 = k`. `Finset.sup` on a nonempty `Finset` into `ℕ` is the exact maximum. |
| `minBisection` (lines 52–53) | line 647 (\(\mathcal{B}(n) = \min_T \mathcal{B}(T)\)) | **FAITHFUL.** `sInf (Set.range (bisectionNumber : Tournament n → ℕ))`. Since `Tournament n` is nonempty for every `n : ℕ`, the range is a nonempty subset of `ℕ`, so `sInf` is its exact minimum and never returns the empty-set junk value `0`. |
| `C` (lines 57–59) | Claimed arithmetic function \(C(n)\) | **FAITHFUL.** `sInf {c : ℕ \| ∃ x y : ℕ, Odd x ∧ Odd y ∧ c = (x + y + Int.natAbs ((n : ℤ) - (x : ℤ) * (y : ℤ))) / 2}`. On `ℕ`, `Odd x` (`∃ m, x = 2*m + 1`) is identical to "positive odd integer". The set is nonempty (`x = 1, y = 1`). For every odd `n` (in particular `2 * k + 1`) and odd `x, y`, `x + y` and `Int.natAbs ((n : ℤ) - x * y)` are both even, so `/ 2` is exact with zero remainder. |

---

## (2) Audit of Theorems, Docstrings, and Vacuity

| Theorem (`Challenge.lean`) | Status & Audit |
|---|---|
| `T_upper` (lines 63–65) | **FAITHFUL.** `1 ≤ k → ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + C (2 * k + 1)`. Non-vacuous; equivalent to \(\mathcal{B}(T) \le (k^2 + C(n) - 1)/2\) because \(k^2 + C(2k+1) - 1\) is even and nonnegative. |
| `T_lower_large` (lines 69–72) | **FAITHFUL.** `1 ≤ k → 4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ) → ∀ T, k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1`. Computing `D = (C (2*k+1) : ℤ) - 3` in `ℤ` avoids `ℕ`-subtraction truncation. Note that `k = 1` (`n = 3`, `C = 2`, `D = -1`) satisfies `hD` (`-4 < 1`); the conclusion `3 ≤ 2 * 1 + 1` is still true (and covered via `T_small`). Non-vacuous and matches its docstring. |
| `T_residual` (lines 76–79) | **FAITHFUL.** `k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ)` maps under `2 * k + 1` to `{23, 29, 31, 33, 39, 41, 71}`—all seven residual orders match exactly. |
| `T_small` (lines 82–84) | **FAITHFUL.** `1 ≤ k` and `k ≤ 10` corresponds to odd `3 ≤ n ≤ 21`. Exact match. |
| `T_lower` (lines 87–89) | **FAITHFUL.** Universal lower bound for all odd `n = 2*k + 1 ≥ 3`. Exact match. |
| `T_exact` (lines 93–95) | **FAITHFUL.** `2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1)`. Strictly better than a bare `ℕ`-division equality because it simultaneously proves `k ^ 2 + C (2 * k + 1) ≥ 1`, exact divisibility `2 ∣ (k ^ 2 + C (2 * k + 1) - 1)`, and `minBisection (2 * k + 1) = (k ^ 2 + C (2 * k + 1) - 1) / 2`. |
| `T_exact_literal` (lines 99–101) | **FAITHFUL.** `minBisection (2 * k + 1) = (k ^ 2 + C (2 * k + 1) - 1) / 2`. Immediate 1-line corollary of `T_exact` (`omega`) matching the literal boxed formula. |

---

## (3) Loophole Analysis

- **No universe or typeclass loopholes**: `Tournament (n : ℕ)` lives in `Type 0` on `Fin n` with no typeclass arguments in any definition or theorem.
- **No emptiness / junk-value loopholes**: `Tournament n` is inhabited for all `n : ℕ`; `Fin n × Fin n` is finite (so `Set.ncard` is exact); `powersetCard (n / 2) univ` is nonempty (so `Finset.sup` is exact); `C n`'s set is nonempty (so `sInf` is exact).
- **No `noncomputable` loophole**: `noncomputable` reflects classical `Set.ncard`/`sInf` and does not weaken propositional truth.
- **Proof-stage hygiene**: When proofs are submitted, verify `#print axioms` allows only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx` and no `Lean.ofReduceBool` / `native_decide`).

---

## (4) Recommendation on Final Target List

**Keep all 7 targets as written**, including both `T_exact` and `T_exact_literal`. `T_exact` is the mathematically canonical statement (ruling out any `ℕ`-division rounding ambiguity), and keeping `T_exact_literal` alongside it costs one line (`have := T_exact k hk; omega`) while directly matching the literal formula in the claim. No edits to `Challenge.lean` are required.
