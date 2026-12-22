# Referee 2 Review — `lean/THRESHOLD_NOTE.md` (`k >= 6912`)

- **Timestamp (UTC)**: 2026-12-20 03:16:54Z
- **Reviewed file**: `lean/THRESHOLD_NOTE.md` (sha256 `0fd0e07159a872ade0669532f9c4ec389fe6c801861550ec5d72f952460848dd`), `lean/threshold_check.py` (sha256 `c44701507d65a25ff4b84b35f24992453774e3c86db063d5b99b22e89c8948ce`)
- **Verdict**: **PASS**

---

## Point-by-Point Check

### 1. Seven steps against Section 6 (`packet_v1.3/PROOF.md` / `packet_v1.2/PROOF.md`)
Checked every step for hidden `kappa >= 20` assumptions or invalid shortcuts:
- **Step 1 (`D` bound)**: `s = ceil(kappa)` gives `D < 3 kappa^2 + 3 kappa + 1 <= alpha kappa^2` for all `kappa >= kappa_0 = 12`. From Section 8, `D >= 3 kappa^2 - kappa - 5/2 >= 417.5 >= 1` at `kappa >= 12`.
- **Step 2 (`(N1)`, `(N0)`)**: `4D <= 4 alpha kappa^2 <= 4 kappa^3 = k` because `kappa >= 12 > alpha`; with `D >= 1`, `4D >= 2D + 2 > 2D + 1` gives `(N1)`.
- **Step 3 (`(N2)`)**: `h_1 = ceil(sqrt(D)) < sqrt(D) + 1 <= beta kappa`, `D_{h_1} <= (alpha + beta^2 + beta/kappa_0) kappa^2`, and `(D + h_1^2)/(2 h_1) = (D/h_1 + h_1)/2 < sqrt(D) + 1/2 <= sigma kappa`. No hidden `kappa >= 20` assumption.
- **Step 4 (`s <= s*`)**: `s^2 + s <= rho kappa^2`, `D_s <= (alpha + rho) kappa^2`, `k - 2s^2 - 2s >= (4 kappa - 2 rho) kappa^2 > 0`, and `k/(k - 2s^2 - 2s) <= 4 kappa/(4 kappa - 2 rho) <= r`.
- **Step 5 (`(N3)`)**: `k > D + D_s` from `4 kappa > 2 alpha + rho`; second clause `(k - s)(k - D_s) > (s + 1)k` follows from `(N0)`, `k - 2s^2 - 2s > 0`, and `k >= 6912 >= 101` by the Section 6 Remark (previously verified airtight for all `k >= 101`).
- **Step 6 (`(U)`)**: By `(A2)`, `2s + b <= 2D` and `s >= 0`, so `2s + 2b = 2(2s + b) - 2s <= 4D` identically (no `kappa >= 20` assumption). Hence `(k - 2s - 2b)/k >= 1 - 4D/k >= 1 - alpha/kappa`, and `(1 - alpha/kappa)(4 kappa - alpha - rho)/2 > alpha >= (D - s^2 - s)/kappa^2`.
- **Step 7 (`(V)`)**: `W <= s + 1` uses `2s(s + 1) <= k/2`, which follows from `rho <= kappa`. The `-8D` bound uses only `s >= 1`, `0 <= W <= s + 1`, and `b <= 2D` from `(A2)`. The bound `s l* <= 2(D/3)^{3/2} r <= g kappa^3` uses only `max_{s >= 0} s(D - s^2) = 2(D/3)^{3/2}` and Step 4. Dividing by `kappa^2` yields `(LHS - RHS)/kappa^2 >= (6 - g) kappa - (3/2)(alpha + rho) - 8 alpha`.

### 2. Monotonicity in `kappa >= kappa_0 = 12`
Verified every margin is increasing for all `kappa >= 12` (not just positive at `12`):
- Every upper-bound constant (`alpha`, `beta`, `sigma`, `rho`, `r`, `g`) is strictly decreasing in `kappa_0`, so the `kappa_0 = 12` values upper-bound all `kappa >= 12`.
- `N0` (`kappa - alpha`), `N2a` (`4 kappa - ...`), `N2b` (`4 kappa - ...`), `N3a` (`4 kappa - ...`), `W` (`kappa - rho`), and `V` (`(6 - g) kappa - ...`, slope `6 - g = 3.3432 > 0`) are all affine in `kappa` with strictly positive slope.
- `N2c`: `P(kappa) = (4 kappa - alpha)(4 kappa - alpha - beta^2 - beta/12) - 4(alpha + 1/144) kappa` has `P'(kappa) = 32 kappa - 4(2 alpha + beta^2 + beta/12) - 4(alpha + 1/144) >= 384 - 54 = 330 > 0` for all `kappa >= 12`.
- `U`: `(1 - alpha/kappa)(4 kappa - alpha - rho)/2` is the product of two positive, strictly increasing functions of `kappa >= 12`.

### 3. Independent recomputation (50-digit `mpmath`)
Recomputed all constants and margins at `kappa_0 = 11, 12, 20`:
- **`kappa_0 = 12` (`k = 6912`)**:
  - `alpha = 469/144 = 3.25694444 <= 3.25695` (minor presentation note: line 17 writes `= 3.25695` rather than `<= 3.25695`; `threshold_check.py` uses exact `469/144`).
  - `beta = 1.8880340 <= 1.88804`, `sigma = 1.8463673 <= 1.84637`, `rho = 3.5629362 <= 3.56294`, `r = 1.1743370 <= 1.17434`, `g = 2.6567848 <= 2.65679`.
  - Margins: `N0 = 8.7431`, `N2a = 37.7641`, `N2b = 34.8149`, `N2c = 1678.7403`, `N3a = 37.9232`, `U = 11.7447`, `W = 8.4371`, `V slope = 3.3432`, `V = 3.8332 > 0`.
- **`kappa_0 = 11` (`k = 5324`)**: `V = -0.7065 < 0`, confirming `k = 6912` is the lowest integer `kappa_0` threshold from this argument.
- **`kappa_0 = 20` (`k = 32000`)**: `alpha = 3.1525`, `sigma = 1.8005`, `rho = 3.3319`, `r = 1.0909`, `g = 2.3502`, matching Section 4 of the note.

### 4. Overlap with `conds5.py` and exhaustion
- Ran `packet_v1.2/code/conds5.py` on `2..100`: passes 43 values, including **every** `k in 86..100` (and 28 values in `2..84`: `2, 4, 7, 10, 13, 42, 47, 52, 57, 58, 62, 63, 66..68, 71..74, 76..84`); fails 56 values, all in `3..85`.
- Combined with the prior `conds5.py` run on `101..33000` (0 fails) and `exhaust.cpp` on `2..100` (0 left), the analytic range `k >= 6912` overlaps `86..7000` (and `101..33000`) with full coverage of all `k >= 2`.

---

## Scope Disclosure
- **Checked by hand**: `lean/THRESHOLD_NOTE.md` and `lean/threshold_check.py`.
- **Run independently (`ulimit -v 3000000`, `python3 -B`)**: 50-digit `mpmath` recomputation of all constants and margins at `kappa_0 = 11, 12, 20`; `conds5.py` on `2..100` (plus prior `101..33000` and `exhaust.cpp` `2..100`).
- **Failed tests**: None.
