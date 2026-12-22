# Statement Fidelity Review — `Challenge.lean` (`GaussVanishing`)

- **Timestamp (UTC)**: 2026-12-21 04:24:47Z
- **File reviewed**: `Challenge.lean`
- **SHA-256 of `Challenge.lean`**: `68673c2c944e7ef9b419e62b4b592145c22ec4ac57d12a2010515a1523c754df`
- **Verdict**: **PASS**
- **Defects by severity**: None (0 P0, 0 P1, 0 P2).
  - *Generality note (acceptable)*: `conjecture_9_2` takes `a : ℤ` (with `Int.gcd a w = 1`), which is strictly more general than `a ∈ ℤ^+` in `thm:9.11` / `conj:13.3`.

---

## 1. Per-Theorem × Per-Check Audit Table

| Theorem | Check 1 (Hypotheses) | Check 2 (Conclusion) | Check 3 (Junk values) | Check 4 (Vacuity / non-squarefree) | Check 5 / 6 (Specific equivalences) |
|---|---|---|---|---|---|
| `conjecture_9_1` (`conj:13.2`) | **PASS**: `0 < a`, `0 < q`, `Nat.Coprime a q`, `2 ≤ v`, `Int.gcd u v = 1`, `Odd w`, `¬(v = 2 ∧ Odd q)`. `u : ℤ` covers `±u/v` (`u = 0` excluded by `gcd(0, v) = v ≥ 2`). `Finset.Ico k0 (k0 + L)` covers all bounded intervals. | **PASS**: `S a q u v k0 L = 0 ↔ v * q ∣ L` (both directions, `ℕ` divisibility). Matches `eq:Sgeneral` / `conj:13.2`. | **PASS**: `(v : ℝ) ≥ 2 > 0`, `(q : ℝ) > 0`; `q / w` exact (`w ∣ q`, `w ≥ 1`); `L = 0` gives `0 = 0 ↔ v * q ∣ 0` (`True`); `w = 1` valid; no `ℕ` subtraction. | **PASS**: Satisfiable including non-squarefree `w` (e.g. `q = 9, v = 4, w = 9`; `q = 225, v = 4, w = 225`). | **Check 5 PASS**: `w ∣ q`, `Nat.Coprime w v`, and `∀ p, p.Prime → p ∣ q / w → p ∣ v` uniquely determine `w = ∏_{p ∤ v} p^{v_p(q)}` (`eq:Pw`), since `q > 0`. |
| `conjecture_9_2` (`conj:13.3`) | **PASS**: `Odd w` (implies `w ≥ 1`), `a : ℤ`, `Int.gcd a w = 1` (strictly more general than `a > 0`, acceptable). | **PASS**: `T2sum a w k0 L = 0 ↔ Even L ∧ ((w : ℤ) ∣ (L : ℤ) ∨ (w : ℤ) ∣ dcentre k0 L)` with `dcentre k0 L = 2 * k0 + L - 1`. Matches `thm:9.11` without squarefree. | **PASS**: `(w : ℝ) ≥ 1 > 0`; `(-1 : ℂ) ^ k` (`zpow`, base `-1 ≠ 0`); `L = 0` gives `0 = 0 ↔ Even 0 ∧ (w ∣ 0 ∨ ...)` (`True`); `w = 1` reduces to `Even L`; no `ℕ` subtraction. | **PASS**: Satisfiable including non-squarefree `w` (e.g. `w = 9`, `w = 225`). | N/A |
| `assertion_A` | **PASS**: `Odd n` (`n ≥ 1`), `W = 2 ^ s * n` (`W ≥ 1`), `Int.gcd u W = 1`, `orderOf θ = P`, `3 ≤ P`, `Nat.Coprime P W`. `orderOf θ = P ≥ 3` guarantees `θ` is a primitive `P`-th root of unity (`θ ≠ 0`). | **PASS**: `twistedSum θ u b W k0 L = 0 ↔ P * period s W b ∣ L`, with `period s W b = W / 2` iff `(s = 1 ∧ Odd b) ∨ (2 ≤ s ∧ Even b)`, else `W`. Matches written `T(W)` verbatim. | **PASS**: `(W : ℝ) ≥ 1 > 0`; `θ ^ k` (`zpow`, `θ ≠ 0`); `W / 2` in `period` taken only when `s ≥ 1` (exact); `s = 0, n = 1` (`W = 1`) reduces to `P ∣ L`; `L = 0` holds trivially; no `ℕ` subtraction. | **PASS**: Satisfiable including non-squarefree `W` (e.g. `W = 9, P = 4`; `W = 36, P = 5`; `W = 225, P = 4`). | N/A |
| `assertion_B` | **PASS**: `Odd n`, `W = 2 ^ s * n`, `hyp` matches `(s ≥ 2 ∧ gcd(u, W) = 1 ∧ Odd b) ∨ (s = 1 ∧ gcd(u, n) = 1 ∧ Even u ∧ Odd b)` verbatim. | **PASS**: `twistedSum 1 u b W k0 L = 0 ↔ (W : ℤ) ∣ (L : ℤ) ∨ (W : ℤ) ∣ dcentre k0 L - d`, with `(1 : ℂ) ^ k = 1` for all `k : ℤ`. | **PASS**: `s ≥ 1` in both branches of `hyp`, so `W ≥ 2` is even, `(W : ℝ) > 0`, and `W / 2` is exact; `s = 1, n = 1` (`W = 2`) holds; `L = 0` holds trivially; no `ℕ` subtraction. | **PASS**: Satisfiable including non-squarefree `W` (e.g. `W = 18`, `W = 36`, `W = 450`, `W = 900`). | **Check 6 PASS**: Under `hyp`, an odd `d : ℤ` with `W ∣ u * d + b - W / 2` always exists and is unique mod `W` (for `s = 1`, `u * d + b - n` is automatically even so `2n ∣ u d + b - n ⇔ n ∣ u d + b`, and `Odd d` picks the unique odd lift). Universal quantification over `d` is therefore equivalent to the written statement. |

---

## 2. Independent Exact Cyclotomic Test Table (`test_fidelity.py`, `test_fidelity.log`)

Exact reduction modulo `Phi_N(X)` in `SymPy` (zero floating-point arithmetic), verifying all Lean hypotheses and comparing exact vanishing against the Lean RHS across 12 parameter sets (including `w = 9`, `W = 9, 18, 36`, `L = 0, 1`, negative `k0`, and `W = 1`):

| Test case | Parameters | Exact sum = 0? | Lean RHS | Result |
|---|---|---:|---:|---|
| `conjecture_9_1` (`w = 9`, empty) | `a=1, q=9, u=-1, v=4, w=9, k0=-5, L=0` | `True` | `True` | MATCH |
| `conjecture_9_1` (`w = 9`, singleton) | `a=1, q=9, u=1, v=4, w=9, k0=-3, L=1` | `False` | `False` | MATCH |
| `conjecture_9_1` (`w = 9`, vanish) | `a=2, q=9, u=-3, v=4, w=9, k0=-7, L=36` | `True` | `True` | MATCH |
| `conjecture_9_1` (`q = 18, v = 2, w = 9`) | `a=5, q=18, u=1, v=2, w=9, k0=0, L=18` | `False` | `False` | MATCH |
| `conjecture_9_2` (`w = 9`, `D = 9` vanish) | `w=9, a=-2, k0=3, L=4` (`D=9`) | `True` | `True` | MATCH |
| `conjecture_9_2` (`w = 9`, nonvanish) | `w=9, a=1, k0=3, L=6` (`D=11`) | `False` | `False` | MATCH |
| `assertion_A` (`W = 9, P = 4`, vanish) | `s=0, n=9, u=1, b=2, P=4, k0=-4, L=36` | `True` | `True` | MATCH |
| `assertion_A` (`W = 9, P = 4`, nonvanish) | `s=0, n=9, u=1, b=0, P=4, k0=0, L=12` | `False` | `False` | MATCH |
| `assertion_A` (`W = 1, P = 3`, vanish) | `s=0, n=1, u=1, b=0, P=3, k0=-2, L=3` | `True` | `True` | MATCH |
| `assertion_B` (`W = 18, s = 1`, `D = d` vanish) | `s=1, n=9, u=2, b=1, d=13, k0=5, L=4` (`D=13`) | `True` | `True` | MATCH |
| `assertion_B` (`W = 36, s = 2`, `D = d` vanish) | `s=2, n=9, u=1, b=1, d=17, k0=0, L=18` (`D=17`) | `True` | `True` | MATCH |
| `assertion_B` (`W = 36, s = 2`, nonvanish) | `s=2, n=9, u=1, b=1, d=17, k0=0, L=10` (`D=9`) | `False` | `False` | MATCH |
