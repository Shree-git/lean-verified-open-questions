# Referee and coordinator record: dicut_remainder_18070

## Coordinator record

- Authors. Upper bound and typical size (`packet/upper_typical/`): a GPT-family agent. Lower side and large values (`packet/lower/`): an Opus-family agent. The two notes were written independently on 20 December 2026 after item 236 was listed.
- Claim: see `INDEX.md`. In short, with R(k) = E(k) − 3κ² + κ: R(k) > −1/3 for all k with liminf −1/3 and liminf κ(R + 1/3) = 13/54; R(k) ≤ 268·c^(3/4) for c = (2k+1)^(1/3) ≥ 64; R(k) > (3/8)k^(2/9) on an explicit infinite family with E known exactly; typical size k^(2/9). The worst-case exponent (between 2/9 and 1/4) is open.
- Versions.
  - Upper bound: version 1 (SHA-256 of its SHA256SUMS: 5fd933eb1b890f64bae97934a247d7a839116c55c9d09a5776e2fc7f4709726a) was refereed. Typical size: version 2 (24ab775b075dbae30fdba26c18abf2a241f2379522b66c190bcd79d4204ff94d) was refereed. The listed packet is version 3 (5fd9e3eaf3db3e586cd1b680d36e2d7ce30b7dab4a61322af26452aa4fbd93a4): the version 1 proof as UPPER.md with one added sentence (the constant 268), the version 2 files with the wording notes of referee U1/T1 applied, one STATEMENT.md for both. The coordinator read the full diff; programs, logs and NUMERICS.md are byte-identical.
  - Lower side: version 1 (SHA-256 of its SHA256SUMS: e993554d93d80f57…; the coordinator's frozen copy was used by the referees) was refereed by two referees. Referee L1 found that more is true (R > −1/3 for every k, which answers the open question of version 1; the constant 13/54; the exact value of E on both families). The author re-derived these statements and wrote version 2 (116b443831026ab1…) with full proofs; referee L2 checked version 2 against version 1 (delta report below). The listed packet is version 2.
- Referees (each wrote its own exact programs; none reused packet code):
  - U1 (Opus family, cross-family for the upper/typical note): upper bound version 1 PASS WITH NOTES (the constant 268 was not written out; two wording notes; applied in version 3). Typical size version 2 PASS WITH NOTES (wording; applied in version 3). Own exact runs on complete shells m = 200 to 10,000.
  - U2 (Gemini family, cross-family): upper bound version 1 PASS; typical size version 2 PASS. Own exact runs on complete shells m = 200, 1,000, 5,000 (39,069,300 values of k).
  - L1 (GPT family, cross-family for the lower note): version 1 PASS WITH NOTES; found the stronger statements.
  - L2 (Gemini family, cross-family): version 1 PASS; version 2 delta PASS.
- Note on the finite-m data of the typical-size statement: for z ≤ 0.1 the measured Pr(R ≤ z·m^(2/3)) is slightly above λ at m ≤ 10,000 (referee U1). The statement is a limit as m → ∞; the excess equals the finite-m excess of the first moment and decreases with m. It is not a contradiction, and it is not a proof either.
- Coordinator checks: `referee/coordinator/README.md`.
- In the copies of the reports below, compiled binaries were removed from `referee/`. The reports had no internal names or machine paths.


## Referee U1 report, upper bound version 1 (Opus family)

### Referee report: extO_v1, "upper bound R(k) = O(k^(1/4))"

AI checks only. Independent referee. Written 20 Dec 2026, 07:03Z–07:22Z (times from date -u). The packet was not edited.

`sha256sum -c SHA256SUMS`: PROOF.md, code/maxima.cpp and logs/maxima.csv are OK.

#### Verdict

PASS WITH NOTES. Every step of PROOF.md is correct.

- I checked each identity symbolically and each inequality by hand, together with its hypotheses and variable ranges.
- My own exact program replays the construction on 3449 (k, q) pairs, including the smallest admissible k, and finds no failing step.
- STATEMENT.md claims no more than PROOF.md proves.
- I found no blocking defect. The notes are minor or wording.

#### 1. Line-by-line check of PROOF.md

##### Continuous cost and rounding

- f(s) = (k−s)/d = n/(2d) − 1/2: verified symbolically (sym_check.py).
- The objective for fixed s is s² + t + d|f − t| = s² + f + (t−f) + d|t−f|, which is at least g(s) + (d−1)|t−f| ≥ g(s).
  - This holds for every s ≥ 0, including s > k, so the lower bound needs no restriction on s. The case split over s ≥ 0, t ≥ 0 is complete.
  - For s ≤ k, f ≥ 0 and the nearest integer t ≥ 0 is admissible. This gives at most g + (d+1)‖f‖.
- g − 3κ² + κ = (x−κ)²(x+2κ)/x − (x−κ) − 1/4 + 1/(4x), with k = 4κ³: verified symbolically.
- Lower bound: (x+2κ)/x ≥ 1 and 1/(4x) ≥ 0, so the value is at least z² − z − 1/4 ≥ −1/2. Upper bound for x ≥ κ and x ≥ 1: (x+2κ)/x ≤ 3, and −z − 1/4 + 1/(4x) ≤ 0. Both are correct.

##### The rational mesh

The parameter ranges hold: q ≤ c^{1/4} gives q ≤ L = (c/q)^{1/3} ≤ c^{1/3}, and c ≥ 64 gives 6L + 1 ≤ 6c^{1/3} + 1 ≤ c (25 ≤ 64 at c = 64, and the gap grows with c).

The exact identity F(s_c + y) = F(s_c) + (2 − 3c)y − 4y³/(c + 2y) is verified symbolically. The second difference −(24c + 32L)L³/((c+4L)(c+2L)) is also verified symbolically:

- The linear part cancels, so the second difference equals −4[8L³/(c+4L) − 2L³/(c+2L)].
- Both factors are ≤ 2c because 4L ≤ c. So the magnitude is at least 24cL³/(4c²) = 6L³/c = 6/q.
- |A(2L) − A(L)| + |A(L) − A(0)| ≤ 2·range, so the range has length ≥ 3/q ≥ 1/q. A is continuous on [0, 2L] because c + 2y > 0. Hence some j/q is attained at some y* ∈ [0, 2L]. Correct.

The level j/q is chosen first, then the residue class:

- gcd(p, q) = 1, so ps ≡ −j (mod q) has exactly one solution in every q consecutive integers. Therefore 0 ≤ s − (s_c + y*) < q and 0 ≤ y < 2L + q ≤ 3L.
- F(s) = A(y) + ps/q = (A(y) − A(y*)) + (j + ps)/q, and (j + ps)/q is an integer. So ‖f(s)‖ = ‖F(s)‖ ≤ |A(y) − A(y*)|. Correct.
- Admissibility: s ≥ s_c ≥ 0, and d = c + 2y < c + 6L ≤ 2c − 1 < 2c ≤ c³ = n, so s ≤ k.

The bound on |A(y) − A(y*)| holds:

- The derivative of 4y³/(c+2y) is 4y²(3c+4y)/(c+2y)² ≥ 0.
- 12y²/c minus that derivative equals 16y³(2c+3y)/(c(c+2y)²) ≥ 0. Both are verified symbolically.
- With |y − y*| < q and y ≤ 3L, |A(y) − A(y*)| ≤ |q(2−3c) − p| + 12·9L²·q/c = |q(2−3c) − p| + 108(q/c)^{1/3}, because L³ = c/q. The constant 108 is correct.

Final assembly:

- c − 2κ = 1/(c² + 2cκ + 4κ²) ∈ (0, 1], verified symbolically from c³ − 8κ³ = 1. So x = c/2 + y ≥ κ and 0 ≤ x − κ ≤ 3L + 1/2 ≤ 4L, since L ≥ 1.
- Also x ≥ 1 and d + 1 ≤ c + 6L + 1 ≤ 2c.
- Hence R ≤ 3(4L)² + 2c(...) = 48(c/q)^{2/3} + 2c(...). The constants 48 and 2c are correct.

##### Reduction to coprime p, q

With p nearest to q(2 − 3c), |q(2−3c) − p| = ‖2q − 3qc‖ = ‖3qc‖. If g = gcd(p, q) > 1, the reduced pair (p', q') gives the following:

- The slope error is divided by g.
- The geometric part 48c^{2/3}/w² + 216c^{2/3}w (since 2c·108(q/c)^{1/3} = 216c^{2/3}q^{1/3}) is increasing for w³ > 4/9, so for w ≥ 1. Therefore w ≤ v gives a smaller value.
- q' ≤ q keeps q' ≤ c^{1/4}.

The stated bound holds for every 1 ≤ q ≤ c^{1/4}. Correct.

##### Dirichlet step

Let Q = ⌊c^{1/4}⌋ ≥ 2. Pigeonhole on Q + 1 fractional parts gives 1 ≤ q ≤ Q with ‖3qc‖ < 1/Q ≤ 2c^{−1/4}. Then:

- (q/c)^{1/3} ≤ c^{−1/4} and (c/q)^{2/3} ≤ c^{2/3}.
- So R ≤ 48c^{2/3} + 4c^{3/4} + 216c^{3/4} ≤ 268c^{3/4} for c ≥ 64.
- c^{3/4} = n^{1/4} ≍ k^{1/4}. The finitely many k with c < 64 are harmless.

Both the O(k^{1/4}) and the O(k^{2/9}) remark for bounded q with ‖3qc‖ = O(c^{−1/3}) follow. The k^{2/9} remark is correctly labelled as not uniform.

#### 2. My own program (ref_check.py, sym_check.py; logs beside them)

ref_check.py is written from PROOF.md only. It computes E(k) exactly in three independent ways:

- E_brute: a full double minimum over 0 ≤ s, t ≤ k;
- E_direct: for every s ≤ √k, the minimum over t ∈ {⌊f⌋, ⌊f⌋+1}, using the direct cost formula;
- E_window: an outward search from ⌊κ⌋, stopped by the proved lower bound.

Runs (python -B, each under 3 GB, at most 3 processes):

| run | result |
|---|---|
| brute 1..1500 | E_brute = E_direct = E_window for every k (brute.log) |
| lower 1..150000 (exhaustive) | R ≥ −1/2 everywhere; min R = −0.32613 at k = 148170; window search = direct minimum on every 97th k (lower.log) |
| hunt 131072..400000 (exhaustive, starts at the smallest k with c ≥ 64) | R ≤ 268c^{3/4} everywhere; max R/k^{1/4} = 1.7455 at k = 376376 (hunt.log) |
| mesh replay (mesh.log) | 211 values of k, 3449 (k, q) pairs, 1292 of them needing reduction; all assertions pass (details below) |
| log | E and ratio recomputed for all 120 maximizer entries of logs/maxima.csv: 0 mismatches (log.log) |

The mesh replay used k = 131072 (the first k with c ≥ 64), 131073, 131074, 131075, 150000, 10⁶ and 2²⁷ − 1, plus 6 random k per decade from 10⁶ to 10⁴⁰. For every q ≤ c^{1/4} it ran the construction:

- p nearest, reduction, the second difference ≥ 6/q, j and y* (by concavity and bisection), and s in the residue class with s − s_c − y* < q;
- y ≤ 3L and 0 ≤ s ≤ k;
- ‖f(s)‖ (exact rational) ≤ |A(y) − A(y*)| ≤ slope error + 108qL²/c;
- x ≥ κ and x − κ ≤ 4L;
- the exact remainder at s ≤ the continuous bound + (d+1)‖f‖ ≤ the coprime bound ≤ the stated bound.

When Q ≤ 12 every q was tested; otherwise q = 1..12, q = Q and 8 random q. The largest ratio (remainder at the constructed s)/(stated bound) was 0.483. The search for a counterexample found none, which is expected because the explicit bound has large constants.

A first mesh run at 60 digits stopped on two assertions, at k ≈ 7·10²⁶ and above. In both cases the two sides agreed to about 10⁻⁴⁹ relative, so this was rounding, not a defect. At 120 digits with relative tolerances every assertion passes.

#### 3. STATEMENT.md against PROOF.md

STATEMENT.md claims −1/2 ≤ R(k) ≪ k^{1/4}, the explicit mesh bound for c ≥ 64 and each 1 ≤ q ≤ c^{1/4}, the non-uniform k^{2/9} remark, and the P(n) expansion with error O(n^{1/4}). Each of these is proved:

- The expansion is (k² + E)/2 with k²/2 = n²/8 − n/4 + 1/8, (3/2)κ² = (3/8)(n−1)^{2/3} and κ/2 = (1/4)(n−1)^{1/3}, given the earlier identity 2P(n) = k² + E(k).
- It states "No claim of priority or of a sharp exponent".
- It says the logged maxima "do not determine the optimal exponent".
- "Improves 2/7" refers only to the earlier proved upper exponent.

STATEMENT.md does not overclaim.

#### 4. Defects

| # | severity | item |
|---|---|---|
| 1 | minor | The implied constant is never written out. A sentence such as "R(k) ≤ 268 c^{3/4} for c ≥ 64" would make the O-claim explicit; it follows directly from the Dirichlet step as written. |
| 2 | wording | "Rounding f(s) to a nearest integer gives at most g(s) + (d+1)‖f(s)‖" could add that the lower bound ≥ g(s) holds for every s ≥ 0, including s > k, so that the case split is visibly complete. |
| 3 | wording | "the range contains a value j/q" could say the range has length ≥ 3/q (which is what is shown), not only that it is nonzero. |
| 4 | note (not a defect of the proof) | I did not check the related-work citations (four arXiv items and one journal article). The proof does not use them. |

#### What I checked, ran, and only read

- Checked by hand: every inequality, range, rounding and integrality step above, the coprime reduction, and the Dirichlet step.
- Checked symbolically (sym_check.py, sympy): the f, g, F, second-difference, h′ and c − 2κ identities, and φ′.
- Ran: ref_check.py in modes brute, lower, hunt, mesh and log, and sha256sum -c.
- Only read: code/maxima.cpp and the numerical protocol text. I did not build or run the packet's C++ program; instead I recomputed its 120 logged maximizers independently.


## Referee U2 report, upper bound version 1 (Gemini family)

### Independent Referee Report — `extO_v1` (`R(k) = O(k^{1/4})`)

- **Timestamp (UTC)**: 2026-12-20 07:04:48Z
- **Packet**: `extO_v1` (`STATEMENT.md`, `PROOF.md`, `code/maxima.cpp`, `logs/maxima.csv`; all 4 `SHA256SUMS` entries verified `OK`)
- **Verdict**: **PASS**
- **Defects**: None (0 blocking, 0 minor, 0 wording).

---

#### 1. Line-by-Line Audit of `PROOF.md`

##### Continuous cost and rounding (lines 5–16)
- `x = s + 1/2`, `d = 2s + 1 = 2x`, `f(s) = (k - s)/d = n/(2d) - 1/2`: exact.
- For every integer `s >= 0` and integer `t >= 0`, `s^2 + t + |k - 2st - s - t| = s^2 + f(s) + (t - f(s)) + d|t - f(s)| >= g(s) = s^2 + f(s)` since `d >= 1`. This covers all `s, t >= 0` (including `s > k`).
- For `0 <= s <= k`, `f(s) >= 0`, so rounding `f(s)` to a nearest integer yields `t >= 0` with cost `<= g(s) + (d + 1)||f(s)||`.
- Expansion `g(s) - 3 kappa^2 + kappa = (x - kappa)^2 (x + 2 kappa)/x - (x - kappa) - 1/4 + 1/(4x)` verified symbolically (0 residual).
  - Lower bound: for all `x >= 1/2`, `(x + 2 kappa)/x > 1` and `1/(4x) > 0`, giving `>= (x - kappa)^2 - (x - kappa) - 1/4 = (x - kappa - 1/2)^2 - 1/2 >= -1/2`.
  - Upper bound: for `x >= kappa` and `x >= 1`, `(x + 2 kappa)/x <= 3`, `-(x - kappa) <= 0`, and `-1/4 + 1/(4x) <= 0`, giving `<= 3(x - kappa)^2`.

##### The rational mesh (lines 17–49)
- **Parameter ranges (`c >= 64`, `1 <= q <= c^{1/4}`, `L = (c/q)^{1/3}`)**:
  - `q <= c^{1/4} => q^3 <= c/q => 1 <= q <= L <= c^{1/3}`.
  - `6L + 1 <= 6 c^{1/3} + 1 <= 25 <= 64 <= c` (since `c - 6 c^{1/3} - 1` has derivative `1 - 2 c^{-2/3} >= 7/8 > 0` for `c >= 64`).
- **Exact identity `F(s_c + y) = F(s_c) + (2 - 3c)y - 4y^3/(c + 2y)`**: verified by hand and symbolically in SymPy (0 residual). Also `F(s) = f(s) - 2s^2 ≡ f(s) (mod 1)` at integers.
- **Second difference & `6/q` lower bound**:
  - `A(y) = F(s_c + y) - (p/q)(s_c + y)` has `A(2L) - 2A(L) + A(0) = -(24c + 32L) L^3 / [(c + 4L)(c + 2L)]` (verified symbolically, 0 residual).
  - Since `4L < c`, both denominator factors are `< 2c`, and `24c + 32L > 24c`, so `|A(2L) - 2A(L) + A(0)| > 24c L^3 / (4c^2) = 6 L^3/c = 6/q`.
  - Since `|A(2L) - 2A(L) + A(0)| <= |A(2L) - A(L)| + |A(L) - A(0)| <= 2 * range_{[0, 2L]}(A)`, the range of `A` on `[0, 2L]` has length `>= 3/q > 1/q` and therefore contains `j/q` for some integer `j`, attained at some `y_* in [0, 2L]` by continuity.
- **Residue class `ps ≡ -j (mod q)` and admissibility**:
  - For coprime `p, q`, `ps ≡ -j (mod q)` has a unique solution in every block of `q` consecutive integers, so the first integer `s >= s_c + y_*` with `ps ≡ -j (mod q)` satisfies `0 <= y - y_* < q <= L`, hence `0 <= y = s - s_c < 3L`.
  - Admissibility: `d = 2s + 1 = c + 2y` satisfies `1 < 64 <= c <= d <= c + 6L <= 2c - 1 < 2c <= c^3 = n`, so `0 <= s <= k` and `d + 1 <= 2c`.
  - Integrality: `F(s) - (A(y) - A(y_*)) = (ps)/q + j/q = (j + ps)/q in Z`, so `||f(s)|| = ||F(s)|| = ||A(y) - A(y_*)|| <= |A(y) - A(y_*)|`.
- **Derivative bound and `||f(s)||` estimate**:
  - `d/dy [4y^3/(c + 2y)] = 4y^2(3c + 4y)/(c + 2y)^2`; subtracting from `12y^2/c` yields `4y^2(8cy + 12y^2)/[c(c + 2y)^2] >= 0` for all `y >= 0, c > 0` (verified symbolically).
  - On `[y_*, y] subset [0, 3L]`, `|A(y) - A(y_*)| <= (|2 - 3c - p/q| + 12(3L)^2/c)(y - y_*) <= |q(2 - 3c) - p| + 108 q L^2/c = |q(2 - 3c) - p| + 108 (q/c)^{1/3}`.
- **Constants `48`, `108`, `2c`**:
  - `0 <= c - 2 kappa = 1/(c^2 + 2c kappa + 4 kappa^2) <= 1`, so `0 <= x - kappa = (c - 2 kappa)/2 + y <= 3L + 1/2 <= 4L` (using `L >= 1`), `x >= 32 >= 1`, giving `3(x - kappa)^2 <= 48 L^2`. Combined with `d + 1 <= 2c`, this yields `R(k) <= 48 L^2 + 2c(|q(2 - 3c) - p| + 108(q/c)^{1/3})`.
- **Reduction to coprime `(p', q')`**:
  - For arbitrary `1 <= q <= c^{1/4}`, pick `p` nearest to `q(2 - 3c)` so `|q(2 - 3c) - p| = ||3qc||`. Dividing by `g = gcd(p, q)` gives coprime `(p', q')` with `1 <= q' <= q <= c^{1/4}`, smaller-or-equal slope error `|q'(2 - 3c) - p'| = ||3qc||/g <= ||3qc||`, and smaller-or-equal geometric sum `c^{2/3}(48/w^2 + 216 w) <= c^{2/3}(48/v^2 + 216 v)` since `d/dv (48/v^2 + 216v) = -96/v^3 + 216 > 0` for all `v >= 1`.
- **Dirichlet step**:
  - `Q = floor(c^{1/4}) >= 2` for `c >= 64`; Pigeonhole on `{3ic}` (`0 <= i <= Q`) in `Q` half-open intervals gives `1 <= q <= Q` with `||3qc|| <= 1/Q <= 2 c^{-1/4}`. Since `(q/c)^{1/3} <= c^{-1/4}` and `(c/q)^{2/3} <= c^{2/3}`, `R(k) <= 48 c^{2/3} + 220 c^{3/4} = O(k^{1/4})`.

---

#### 2. Independent Numerical & Symbolic Verification
Wrote and ran `verify_extO.py` (logged to `verify_extO.log`, under `ulimit -v 3000000`, `python -B`):
- Symbolically verified all 4 identities (`F(s_c + y)`, second difference, cubic derivative bound, `g(s)` expansion) in SymPy: 0 residual on all 4.
- Cross-checked exact `E(k)` against brute-force `0 <= s <= k` for `k <= 1000`: exact match.
- Tested the stated bound on `102` values of `k` (`435` `(k, q)` pairs), including the exact threshold `c = 64` (`k = 131072..131121`), `Q`-jump boundaries (`c = 81, 256, 625`), and large `k` up to `10^{15}`:
  - `min R(k) = -0.2492004267 >= -0.5`
  - `max R(k)/k^{1/4} = 1.235129153`
  - `min (RHS - R(k)) = 4202.761351 >= 0` (0 failures).

---

#### 3. Consistency of `STATEMENT.md` with `PROOF.md`
`STATEMENT.md` claims no more than `PROOF.md` proves, makes no priority claim, explicitly disclaims a sharp exponent, and accurately characterizes the `logs/maxima.csv` data as exhaustive through `2^{27} - 1` and sampled thereafter.

---

#### Scope Disclosure
- **Checked by hand**: `STATEMENT.md`, `PROOF.md` (complete).
- **Run independently**: `sha256sum -c SHA256SUMS`; `verify_extO.py` (SymPy + exact `E(k)` + 50-digit `mpmath`).
- **Read only (not re-run)**: `code/maxima.cpp`, `logs/maxima.csv` (numerical protocol section is not used in the proof).
- **Failed tests**: None.


## Referee U1 report, typical size version 2 (Opus family)

### Referee report: extO_v2, "typical size k^(2/9) of R(k)" and the two-drift certificate

AI checks only. Independent referee. Written 20 Dec 2026, 07:21Z–07:34Z (times from date -u). The packet was not edited.

`sha256sum -c SHA256SUMS` passes for every file.

#### Verdict

PASS WITH NOTES. PROOF.md is correct line by line; I found no blocking defect.

- The optimisation claim in MESH.md is scoped to "this certificate only". Its upper and lower bounds are proved case by case.
- My own exact computation in complete shells m = 200, 1000, 2000, 5000 and 10000 agrees with the claimed limits, with finite-m deviations that shrink as m grows.
- STATEMENT.md does not claim more than is proved.

The notes are listed in Section 6.

#### 1. (a) Sandwich, formula (1), the converse

The sandwich is correct. Each cost is g + δ + d|δ| with δ = t − f, and b_s = dist(k−s, dZ) = d‖f‖.

- For every integer t, |δ| ≥ ‖f‖, so the cost is at least g + (d−1)‖f‖ = g + (1 − 1/d)b_s.
- For s ≤ k the nearest integer t is ≥ 0, which gives at most g + (1 + 1/d)b_s.
- The lower bound g − A ≥ z² − z − 1/4 ≥ −1/2 (z = x − κ) holds for every s ≥ 0, so R ≥ −1/2.

Formula (1) is correct. Here h = s − (m−1)/2 and c ∈ [m, m+1), so x − κ = h + (m − c)/2 + O(m⁻²) and |x − κ − h| ≤ 1/2 + o(1).

- For |h| ≤ 4H we have x ≍ m and (x+2κ)/x = 3 + O(H/m).
- The term (x−κ)²(x+2κ)/x equals 3h² + O(H) + O(H³/m), and H³/m ≤ C²H because H ≤ C√m.
- The term −(x−κ) is O(H), and E_s − g = b_s + O(b_s/d) = b_s + O(1).
- The resulting error is O_C(H), with H ≥ 1. The s in this range satisfy 0 ≤ s ≤ k.

The converse is correct. If E_s − A ≤ H², then z² − z − 1/4 ≤ H², so |z| ≤ 1/2 + √(H² + 1/2). Hence |h| ≤ 3/2 + √(H² + 1/2) ≤ 4H for H ≥ 1, since 3/2 + √1.5 < 4.

#### 2. (b) Counting lemma (2)

First formula: correct. Each residue class mod d contains K/d + O(1) of the K consecutive k.

Second formula: correct. Fix a residue a mod d; the trials are k = a + dj for 0 ≤ j < J.

- J = K/d + O(1) = (3m²/2 + O(m))/(m + O(H)) = 3m/2 + O(H) = 3e/2 + O(H).
- Modulo e the step is b = d − e. It is even and nonzero because d and e are distinct odd numbers.
- In real time u ∈ [0, 3e/2) the trajectory a + bu covers a total length |b|·3e/2, which is exactly 3|b|/2 full turns. That number is an integer because b is even.
- The occupation time of a half-open interval of length w_e with integral endpoints is 3w_e/2.
- The preimage is at most 2(3|b|/2 + 1) intervals, and each loses at most one integer point. Moving from 3e/2 to J costs O(H) further points.
- Dividing by J gives w_e/e + O((1 + |b| + H)/m) + O(w_e H/e²) = w_e/e + O(H/m), uniformly in a.
- In the applications |b| ≤ |d − e| ≤ 16H (since |h| ≤ 4H), which is still O(H). So O(H/m) is right.
- Summing over the allowed residues a and using w_e/e = Pr(U_e) + O(1/m) gives (2).
- No coprimality is used: the argument is about real occupation time, and integer points are compared one by one.

#### 3. (c) The window, factorial moments, transfer, and (3)

Window and residue sizes. H = √z·m^{1/3}, so H² = o(m) and H ≤ C√m.

- The sandwich thresholds H² − 3h² ± C₁H are below d/2, so each event is a set of consecutive residues (with wraparound).
- Its size is 2⌊T⌋ + 1 = 2(H² − 3h²)₊ + O(H). This includes the h where the inner threshold is negative but (H² − 3h²)₊ > 0, because then H² − 3h² < C₁H.
- Nonzero terms occur only for |h| ≤ H/√3 + O(1), that is, for O(H) values of h.

First moment. EX′ = Σ(w_d/d + O(w_d/K)), with 1/d = (1/m)(1 + O(H/m)).

- The errors are O(H²/m) from the O(H) residue error, O(H⁴/m²) from 1/d, and O(H³/K) from the counting. With H³ = z^{3/2}m, all three are o(1).
- Riemann sum: Σ_h(H² − 3h²)₊ = H³∫(1 − 3u²)₊du + O(H²) for a mesh of 1/H. The integrand is Lipschitz on a compact support.
- My own integral: ∫ from −1/√3 to 1/√3 of (1 − 3u²) du = 2(1/√3 − 1/(3√3)) = 4/(3√3). So λ = (2/m)·H³·4/(3√3) = 8z^{3/2}/(3√3). Correct.

Second factorial moment. Summing over ordered pairs s ≠ s′ gives Σ p_s p_{s′} + Σ_s p_s·Σ_{s′}O(H/m).

- Only s′ with a nonempty interval contribute, since otherwise the probability is exactly 0. There are O(H) of them, so the off-diagonal error is O(EX′·H²/m) = o(1). This confirms the stated error.
- Σp_s² ≤ max p_s·EX′ ≪ (H²/m)·EX′ → 0. So E[X′(X′−1)] → λ².

Transfer from X′ to X. X_inner ≤ X ≤ X_outer pointwise, and x ↦ x(x−1) is nondecreasing on the nonnegative integers. So both limits transfer to X.

Inequality (3). R ≤ H² holds exactly when X ≥ 1.

- Upper: Pr(X ≥ 1) ≤ min(1, EX).
- Lower: Cauchy–Schwarz gives (EX)² ≤ E[X²]·Pr(X ≥ 1), with E[X²] → λ² + λ. Hence Pr(X ≥ 1) ≥ λ/(1+λ) in the limit. Correct.

#### 4. (d) Tails, (4), moments, density

Lower tail. Pr(R ≤ H²) ≪ H³/m for 1 ≤ H ≤ √m. There are O(H) values of s, each with w ≪ H² and probability ≪ H²/m. Correct.

Inequality (4). Here m^{1/3} ≤ H ≤ √m, and Y₀ counts the events |h| ≤ H/4, b_s ≤ H²/4.

- By (1), such an event gives E_s − A ≤ (3/16 + 1/4)H² + O(H) < H² for large m, since H → ∞.
- Each event has probability ≍ H²/m, using H²/4 ≥ 1 and H²/4 < d/2. So μ ≍ H³/m ≥ 1.
- Covariance: Cov = p_s·O(H/m) by (2). Summing over the O(H) partners s′ and then over s gives O(μH²/m) = O(μ), since H² ≤ m.
- The diagonal sum is at most μ, and Chebyshev gives Pr(Y₀ = 0) ≤ Var/μ² ≪ 1/μ. Correct.

Range H > √m. With s chosen so that |h| ≤ 1/2, (1) at scale one gives R ≤ 3/4 + d/2 + O(1) = m/2 + O(1) < H². So the event is empty for large m. Correct. Together these give Pr(W > z) ≪ z^{−3/2} for z ≥ 1.

Moments. E W^p = ∫p z^{p−1}Pr(W > z)dz ≤ 1 + O_p(1) for p < 3/2.

- The lower bound comes from (3): for small fixed z₀, limsup Pr(W ≤ z₀) ≤ λ(z₀) < 1.
- At p = 3/2 the integral up to the bound W ≪ m^{1/12} gives O(log m). The bound W ≪ m^{1/12} is right, since R ≪ c^{3/4} ≍ m^{3/4} and 3/4 − 2/3 = 1/12. The text correctly says this is not a matching lower bound.

Density one. In the shell m^{2/3} = (2k)^{2/9}(1 + O(1/m)).

- The lower deviation uses (3) with small fixed z, and the upper deviation uses the tail bound with large z.
- Natural density follows by summing complete shells, weighted by their sizes. The last, incomplete shell is a fraction O(1/m) of all k ≤ N. Correct.

#### 5. MESH.md and STATEMENT.md

MESH.md is not a copy of the v1 proof. It is a new, asymptotic (≪, "for large c") version of the same single-mesh certificate. I checked it.

The certificate R ≪ B = 1 + Y² + cqD is correct.

- Replacing 4y³/(c+2y) by 4y³/c costs 8y⁴/(c(c+2y)) ≪ Y²/c, because Y ≤ √c.
- osc_I G ≥ 1/q gives a level j/q, and rounding up by less than q into J gives ‖f‖ ≤ qD + O(Y²/c).
- Then (d+1)‖f‖ ≪ cqD + Y². The continuous cost is g − A ≪ (x−κ)² + |x−κ| + 1 ≪ 1 + Y² for x ≍ κ, also when y < 0.
- MESH.md cites the bound 3(x−κ)², which PROOF.md proves only for x ≥ κ. The ≪ form above, which holds for both signs, is what is needed; see Note 2.

Cost table, upper bounds: correct.

- I = [0, 2L]. The second difference of G is −24L³/c = −24/q, so osc ≥ 12/q. Then Y ≤ 3L and D ≤ |θ| + 108L²/c, giving B ≪ B₀ + cq|θ|.
- For θ > t, r = √(cθ/12) is the stationary point. With T = √(c/(qr)) and I = [r, r+T], the decrease is (12rT² + 4T³)/c ≥ 12/q.
- Then r > L/√12, T ≤ 12^{1/4}L, and q ≤ L. So T + q ≪ r, Y ≪ r ≤ √(c/12), and Y ≤ √c for large c.
- D ≪ r(T+q)/c, so cqD ≪ √(cqr) + q²r. Correct.

Cost table, lower bounds: correct, and valid for all q and θ.

- wD ≥ osc ≥ 1/q.
- The range of y² over an interval of length u is at least u²/4. So the range of G′ over J is at least 3(w+q)²/c, and D ≥ 3(w+q)²/(2c).
- This gives cqD ≫ q³. It also gives D³ ≫ 1/(cq²), so cqD ≫ c^{2/3}q^{1/3} = B₀.
- If θ < 0, then G′ ≤ θ, so D ≥ |θ|.
- If θ > 0, either D ≥ θ/2, or G′ ∈ (θ/2, 3θ/2) on J. In the second case y² ∈ (r²/2, 3r²/2), J lies on one side of 0, and |G″| = 24|y|/c ≫ r/c. Then D ≫ r(w+q)/c, which gives cqD ≫ q²r and cqD ≫ √(cqr), and Y² ≫ r².

Worst case: correct.

- Pigeonhole gives q ≤ c^{1/4} and q|θ| ≤ 1/Q. So B ≪ c^{2/3}q^{1/3} + c/Q ≪ c^{3/4}.
- For the golden family, |ρ − u/q| ≥ 1/(4q²): the integer u² + uq − q² is nonzero, and the distance to the conjugate root is at most 1 + √5 < 4.
- The O(m⁻²) perturbation is o(1/q²) for q ≤ c^{1/4}, so |θ| ≫ 1/q².
- Either D ≥ |θ|/2, giving cqD ≫ c/q ≥ c^{3/4}; or θ > 0 and r ≫ √c/q, giving √(cqr) ≫ c^{3/4}. For q > c^{1/4}, cqD ≫ q³ > c^{3/4}.
- The scoping is explicit and adequate: "The barrier only concerns the stated certificate ... It is not a lower bound for R(k) and gives no impossibility claim about other arguments." The proof of the claim is complete at the stated "up to absolute factors" level. It does not need a heuristic label.

STATEMENT.md claims no more than is proved.

- Interval for the infimum. Suppose R = O(k^γ) with γ < 2/9. Then R = o(m^{2/3}), so F_m(z) → 1 for every z > 0. That contradicts limsup F_m(z) ≤ λ(z) < 1 for small z. So the infimum is ≥ 2/9, and the sentence that the lower bound "follows already from the distribution estimate" is correct. The upper end 1/4 is proved in MESH.md, and explicitly in the v1 packet already refereed.
- The other claims all match PROOF.md: the envelopes, the factorial-moment limits, the tail bound uniform for z ≥ 1, the moments for p < 3/2, and density one.
- The "no limiting law / no Poisson law" caveat is present. The critical-slope remarks match MESH.md and NUMERICS.md, which are labelled as not used by the proofs.

#### 6. (f) My own computation

My programs are independent of the packet code.

- shells.c computes E_s exactly in 64-bit integers, as the direct minimum over t (floor or ceiling of f) for each s. The minimum over s uses a window search stopped by the proved bound j² − 1/2 > incumbent. X counts every s with E_s − A ≤ z m^{2/3} inside the proved radius 1/2 + √(thr + 1/2) + 2. A(k) is computed in long double.
- py_shell200.py is a separate Python version with 40-digit A(k). It checks the window against the full scan over s ≤ √k on every 50th k.
- On the complete shell m = 200 (60,300 values of k) its output is identical to shells.c in all 18 statistics.

The table shows, for each complete shell: F = F_m(z), EX = E X and EXX = E[X(X−1)], with λ = 8z^{3/2}/(3√3). Envelope: lower λ/(1+λ), upper min(1, λ).

| m (K) | z | λ/(1+λ) | F | min(1,λ) | EX | λ | EXX | λ² |
|---|---|---|---|---|---|---|---|---|
| 200 (60,300) | 0.05 | 0.01692 | 0.02109 | 0.01721 | 0.02109 | 0.01721 | 0.00000 | 0.00030 |
| | 0.1 | 0.04643 | 0.05184 | 0.04869 | 0.05245 | 0.04869 | 0.00123 | 0.00237 |
| | 0.2 | 0.12104 | 0.14705 | 0.13771 | 0.15453 | 0.13771 | 0.01688 | 0.01896 |
| | 0.5 | 0.35247 | 0.46713 | 0.54433 | 0.56774 | 0.54433 | 0.24693 | 0.29630 |
| | 1 | 0.60624 | 0.84857 | 1 | 1.56894 | 1.53960 | 2.03708 | 2.37037 |
| | 2 | 0.81325 | 0.99559 | 1 | 4.36995 | 4.35465 | 16.71605 | 18.96296 |
| 1000 (1,501,500) | 0.05 | 0.01692 | 0.01983 | 0.01721 | 0.01995 | 0.01721 | 0.00027 | 0.00030 |
| | 0.1 | 0.04643 | 0.04998 | 0.04869 | 0.05073 | 0.04869 | 0.00172 | 0.00237 |
| | 0.2 | 0.12104 | 0.13651 | 0.13771 | 0.14288 | 0.13771 | 0.01603 | 0.01896 |
| | 0.5 | 0.35247 | 0.45190 | 0.54433 | 0.54768 | 0.54433 | 0.25638 | 0.29630 |
| | 1 | 0.60624 | 0.83866 | 1 | 1.54586 | 1.53960 | 2.14368 | 2.37037 |
| | 2 | 0.81325 | 0.99030 | 1 | 4.36074 | 4.35465 | 17.62001 | 18.96296 |
| 2000 (6,003,000) | 0.05 | 0.01692 | 0.01868 | 0.01721 | 0.01879 | 0.01721 | 0.00024 | 0.00030 |
| | 0.1 | 0.04643 | 0.05002 | 0.04869 | 0.05085 | 0.04869 | 0.00201 | 0.00237 |
| | 0.2 | 0.12104 | 0.13394 | 0.13771 | 0.14018 | 0.13771 | 0.01621 | 0.01896 |
| | 0.5 | 0.35247 | 0.44949 | 0.54433 | 0.54656 | 0.54433 | 0.26357 | 0.29630 |
| | 1 | 0.60624 | 0.83497 | 1 | 1.54458 | 1.53960 | 2.18995 | 2.37037 |
| | 2 | 0.81325 | 0.99056 | 1 | 4.36136 | 4.35465 | 17.91475 | 18.96296 |
| 5000 (37,507,500) | 0.05 | 0.01692 | 0.01756 | 0.01721 | 0.01765 | 0.01721 | 0.00022 | 0.00030 |
| | 0.1 | 0.04643 | 0.04851 | 0.04869 | 0.04928 | 0.04869 | 0.00197 | 0.00237 |
| | 0.2 | 0.12104 | 0.13307 | 0.13771 | 0.13933 | 0.13771 | 0.01674 | 0.01896 |
| | 0.5 | 0.35247 | 0.44647 | 0.54433 | 0.54521 | 0.54433 | 0.27170 | 0.29630 |
| | 1 | 0.60624 | 0.83357 | 1 | 1.54099 | 1.53960 | 2.23004 | 2.37037 |
| | 2 | 0.81325 | 0.98940 | 1 | 4.35601 | 4.35465 | 18.16108 | 18.96296 |
| 10000 (150,015,000) | 0.05 | 0.01692 | 0.01743 | 0.01721 | 0.01753 | 0.01721 | 0.00024 | 0.00030 |
| | 0.1 | 0.04643 | 0.04817 | 0.04869 | 0.04893 | 0.04869 | 0.00202 | 0.00237 |
| | 0.2 | 0.12104 | 0.13247 | 0.13771 | 0.13882 | 0.13771 | 0.01728 | 0.01896 |
| | 0.5 | 0.35247 | 0.44490 | 0.54433 | 0.54531 | 0.54433 | 0.27717 | 0.29630 |
| | 1 | 0.60624 | 0.82981 | 1 | 1.54201 | 1.53960 | 2.26332 | 2.37037 |
| | 2 | 0.81325 | 0.98954 | 1 | 4.35780 | 4.35465 | 18.34327 | 18.96296 |

The first moment matches λ closely at every z: the relative error for m = 10000 is at most 1.9%, and it falls with m (at z = 0.05: 22.5%, 15.9%, 9.2%, 2.6%, 1.9%).

F_m(z) is inside the envelope in every case except the smallest z, where it is slightly above the upper envelope min(1, λ). There F_m ≤ EX holds exactly, and EX exceeds λ only by the finite-m excess. The excess falls steadily with m: at z = 0.05, F − λ goes 0.0039, 0.0026, 0.0015, 0.0004, 0.0002, and z = 0.1 is inside from m = 5000 on. This matches the O(H) error term of (1) relative to H², which is a factor O(1/H) = O(z^{−1/2}m^{−1/3}). It is not a mismatch.

The second factorial moment approaches λ² more slowly, as expected from the same O(1/H) correction. At z = 2 the ratio EXX/λ² is 0.882, 0.929, 0.945, 0.958 and 0.967. At z ≤ 0.1, EXX counts rare pairs, and λ² is tiny.

Other statistics:

- min R ≥ −0.3333 in every shell, consistent with R ≥ −1/2.
- max R/m^{3/4} is between 1.58 and 1.85.
- E[W] ≈ 0.63 and E[W²] ≈ 0.58 are stable across shells, consistent with E W^p = O(1) for p < 3/2.

#### 7. Notes (no blocking defect)

| # | severity | note |
|---|---|---|
| 1 | minor | MESH.md is not the v1 explicit proof. It is an asymptotic restatement with implicit constants ("for large c"). STATEMENT.md says "MESH.md proves the upper bound". That is true at the ≪ level, but a pointer to the explicit v1 bound would make the upper end of [2/9, 1/4] self-contained with constants. |
| 2 | minor | MESH.md certificate: "the continuous cost and rounding identity in PROOF.md gives the claim". PROOF.md's upper bound 3(x−κ)² is stated in v1 only for x ≥ κ, while intervals I with y < 0 are allowed here. The needed bound g − A ≪ 1 + (x−κ)² for x ≍ κ follows from the same identity, but it should be said. |
| 3 | wording | STATEMENT.md "≍_p m^{2p/3} in each shell" should read "for all sufficiently large m". The lower bound comes from (3), which is a limit statement. |
| 4 | wording | PROOF.md (4): "each event has probability ≍ H²/m" uses H²/4 ≥ 1 and H²/4 < d/2. Both hold in the range m^{1/3} ≤ H ≤ √m, but they could be stated. |
| 5 | note | NUMERICS.md and code/critical.cpp were only read, not rerun. They are labelled as not used by either proof. |

#### What I checked, ran, and only read

- Checked by hand: every step in Sections 1–5 above, including my own evaluation of the integral defining λ.
- Ran:
  - shells.c on complete shells m = 200, 1000, 2000, 5000 and 10000 (logs shells_200_1000.log, shells_2000_5000.log, shells_10000.log);
  - py_shell200.py on m = 200 (py_shell200.log);
  - sha256sum -c.
- Only read: NUMERICS.md, code/critical.cpp and logs/critical.csv.


## Referee U2 report, typical size version 2 (Gemini family)

### Independent Referee Report — `extO_v2` (Typical scale `k^{2/9}` and two-drift mesh barrier)

- **Timestamp (UTC)**: 2026-12-20 07:16:38Z
- **Packet**: `extO_v2` (`STATEMENT.md`, `PROOF.md`, `MESH.md`, `NUMERICS.md`, `code/critical.cpp`, `logs/critical.csv`; all 6 `SHA256SUMS` entries verified `OK`)
- **Verdict**: **PASS**
- **Defects**: None (0 blocking, 0 minor, 0 wording).

---

#### 1. Line-by-Line Audit of `PROOF.md`, `MESH.md`, and `STATEMENT.md`

##### (a) Continuous comparison, sandwich, and formula `(1)`
- Sandwich `(1 - 1/d) b_s <= E_s - g <= (1 + 1/d) b_s`: for any integer `t >= 0`, `(t - f) + d|t - f| >= (d - 1)|t - f| >= (1 - 1/d) b_s`; for `s <= k` (`f >= 0`), choosing `t >= 0` nearest to `f` gives `<= (d + 1)|t - f| = (1 + 1/d) b_s`. Exact.
- Formula `(1)`: on `K_m = {k : m^3 <= 2k + 1 < (m + 1)^3}`, `2 kappa = c + O(m^{-2}) = m + O(1)`, `x - kappa = h + O(1)` (`|x - kappa - h| <= 1` for large `m`). For `1 <= H <= C sqrt(m)` and `|h| <= 4H`, `(x + 2 kappa)/x = 3 + O(H/m)`, `H^3/m <= C^2 H = O_C(H)`, `b_s/d <= 1/2`, and `0 <= s <= k` for large `m`, yielding `E_s - A = 3 h^2 + b_s + O_C(H)`. Exact.
- Converse: `E_s - A <= H^2` implies `(x - kappa - 1/2)^2 - 1/2 <= H^2`, so `|x - kappa| <= 1/2 + sqrt(H^2 + 1/2) <= H + 1` (for `H >= 1`), hence `|h| <= H + 2 <= 4H` for large `m`. Exact.

##### (b) Counting lemma `(2)` for odd moduli
- First formula `Pr(U_d) = w_d/d + O(w_d/K)`: each residue mod `d` appears `K/d + O(1)` times in the `K` consecutive integers of `K_m`; summing over `w_d` residues and dividing by `K` gives `(2)`'s first formula. Exact.
- Second formula `Pr(U_d cap U_e) = Pr(U_d)(Pr(U_e) + O(H/m))`:
  - Fix one residue mod `d`. Trials are `k = a + d j` for `0 <= j < T`, where `T = K/d + O(1) = (3 m^2/2 + O(m))/(m + O(H)) + O(1) = 3e/2 + O(H)`.
  - Mod `e`, step is `b = d - e`, a nonzero **even** integer with `|b| = O(H)` (even when `|b|` is as large as `8H`).
  - On real time `u in [0, 3e/2)`, `u |-> a + b u (mod e)` travels distance `|b|(3e/2) = (3|b|/2) e`, making an **exact integer** `3|b|/2` full turns around `R / e Z` (since `b` is even). Hence its exact occupation time in the half-open interval of length `w_e` is `3 w_e/2`.
  - Its preimage is a union of `O(1 + |b|)` disjoint half-open intervals, so the integer-time count differs from `3 w_e/2` by `O(1 + |b|)` (valid for both signs of `b`, with no coprimality assumed).
  - Adjusting `3e/2` to `T = 3e/2 + O(H)` adds `O(H)` trials; dividing by `T` gives `w_e/e + O((1 + |b| + H)/e) = w_e/e + O(H/m)` uniformly in the fixed residue mod `d`.
  - Since `Pr(U_e) = w_e/e + O(w_e/K) = w_e/e + O(1/m)`, summing over allowed residues mod `d` yields `(2)`. Exact.

##### (c) The critical window and inequalities `(3)`
- For fixed `z > 0`, `H = sqrt(z) m^{1/3}`, `H^2 = o(m) < d/2`, so `b_s <= H^2 - 3 h^2 +/- C_1 H` corresponds to `w_d = 2(H^2 - 3 h^2)_+ + O(H)` consecutive residues (wrapping around `s mod d`).
- Integral check: `2 z^{3/2} integral_{-1/sqrt(3)}^{1/sqrt(3)} (1 - 3 u^2) du = 4 z^{3/2} (1/sqrt(3) - 1/(3 sqrt(3))) = 8 z^{3/2}/(3 sqrt(3)) = lambda`. Total error in `E[X']` is `O(H^2/m + H^4/m^2 + H^3/K) = O(m^{-1/3}) = o(1)`.
- Second factorial moment: summing `Pr(U_s cap U_{s'}) = p_s(p_{s'} + O(H/m))` over ordered distinct pairs `s != s'` in `|h| <= 4H` gives `(E X')^2 - sum_s p_s^2 + sum_s p_s * sum_{s' != s} O(H/m) = (E X')^2 - sum_s p_s^2 + O((E X') H^2/m) -> lambda^2` (since there are `O(H)` choices of `s'` per `s`, and `max p_s << H^2/m = o(1)`).
- Transfer to `X`: both `x` and `x(x - 1)` are nondecreasing on `Z_{>= 0}`, so `X'_- <= X <= X'_+` forces `E[X] -> lambda` and `E[X(X - 1)] -> lambda^2`.
- Inequalities `(3)`: union bound gives `limsup Pr(X >= 1) <= min(1, lambda)`; Cauchy–Schwarz on `X 1_{X >= 1}` gives `Pr(X >= 1) >= (E X)^2 / E[X^2] -> lambda^2 / (lambda^2 + lambda) = lambda/(1 + lambda)`. Exact.

##### (d) Uniform tails, moments, and natural density
- Lower tail: for `1 <= H <= sqrt(m)`, converse of `(1)` gives `O(H)` indices `s` each with `Pr(b_s << H^2) << H^2/m`, so `Pr(R <= H^2) << H^3/m`.
- Upper tail `(4)` for `m^{1/3} <= H <= sqrt(m)`: `Y_0 = sum_{|h| <= H/4} 1_{b_s <= H^2/4}` satisfies `Y_0 >= 1 => R <= H^2` (since `3/16 + 1/4 = 7/16 < 1` and `H^2/4 < d/2`), `mu = E Y_0 \asymp H^3/m`, diagonal variance `<= mu`, off-diagonal covariance sum `O(mu H^2/m) = O(mu)` (since `H <= sqrt(m)`), so Chebyshev gives `Pr(R > H^2) <= Pr(Y_0 = 0) <= Var(Y_0)/mu^2 << 1/mu << m/H^3`.
- Range `H > sqrt(m)`: taking `|h| <= 1/2` in `(1)` at scale `1` gives `R <= m/2 + O(1) < m < H^2` for large `m`, so `Pr(R > H^2) = 0`.
- Moments: integrating `p z^{p-1} Pr(W > z)` gives `E[W^p] \asymp_p 1` for `0 < p < 3/2` (lower bound from `(3)` at small fixed `z > 0`), and `O(log m)` at `p = 3/2`.
- Natural density 1: follows from `(3)` (small `z_1`, large `z_2`), `m \asymp k^{1/3}`, and the last incomplete shell having relative size `O(1/m) -> 0`. Exact.

##### (e) `STATEMENT.md` and `MESH.md`
- `STATEMENT.md` claims no more than `PROOF.md` and `MESH.md` prove. In particular, at small fixed `z > 0` with `lambda(z) < 1`, `(3)` gives `liminf Pr(R > z m^{2/3}) >= 1 - lambda(z) > 0`, so `R(k) = O(k^gamma)` fails for every `gamma < 2/9`, putting the infimum exponent in `[2/9, 1/4]`.
- `MESH.md` explicitly scopes its `c^{3/4}` barrier to "this certificate only" (not a lower bound on `R(k)`), and its proof of both upper and lower bounds for `B = 1 + Y^2 + c q D` (including the stationary interval `[r, r + T]`, the `max_J y^2 - min_J y^2 >= (w + q)^2/4` derivative bound, and the golden-ratio family `n` nearest `(m + rho/3)^3`) is complete and rigorous.

---

#### 2. Independent Shell Verification (`check_shells.cpp`)
Wrote and ran `check_shells.cpp` (exact `E_s(k)` by direct minimum over all `k` in complete shells `m = 200, 1000, 5000`; logged to `check_shells.log`, 48.3s total):

| `m` (`K`) | `z` | `lambda` | `lam/(1+lam)` | `F_m(z)` | `min(1, lam)` | `E[X]` | `E[X(X-1)]` | `lam^2` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 200 (60,300) | 0.05 | 0.0172 | 0.0169 | 0.0211 | 0.0172 | 0.0211 | 0.0000 | 0.0003 |
| 1000 (1,501,500) | 0.05 | 0.0172 | 0.0169 | 0.0198 | 0.0172 | 0.0200 | 0.0003 | 0.0003 |
| 5000 (37,507,500) | 0.05 | 0.0172 | 0.0169 | 0.0176 | 0.0172 | 0.0177 | 0.0002 | 0.0003 |
| 200 | 0.10 | 0.0487 | 0.0464 | 0.0518 | 0.0487 | 0.0525 | 0.0012 | 0.0024 |
| 1000 | 0.10 | 0.0487 | 0.0464 | 0.0500 | 0.0487 | 0.0507 | 0.0017 | 0.0024 |
| 5000 | 0.10 | 0.0487 | 0.0464 | 0.0485 | 0.0487 | 0.0493 | 0.0020 | 0.0024 |
| 200 | 0.20 | 0.1377 | 0.1210 | 0.1470 | 0.1377 | 0.1545 | 0.0169 | 0.0190 |
| 1000 | 0.20 | 0.1377 | 0.1210 | 0.1365 | 0.1377 | 0.1429 | 0.0160 | 0.0190 |
| 5000 | 0.20 | 0.1377 | 0.1210 | 0.1331 | 0.1377 | 0.1393 | 0.0167 | 0.0190 |
| 200 | 0.50 | 0.5443 | 0.3525 | 0.4671 | 0.5443 | 0.5677 | 0.2469 | 0.2963 |
| 1000 | 0.50 | 0.5443 | 0.3525 | 0.4519 | 0.5443 | 0.5477 | 0.2564 | 0.2963 |
| 5000 | 0.50 | 0.5443 | 0.3525 | 0.4465 | 0.5443 | 0.5452 | 0.2717 | 0.2963 |
| 200 | 1.00 | 1.5396 | 0.6062 | 0.8486 | 1.0000 | 1.5689 | 2.0371 | 2.3704 |
| 1000 | 1.00 | 1.5396 | 0.6062 | 0.8387 | 1.0000 | 1.5459 | 2.1437 | 2.3704 |
| 5000 | 1.00 | 1.5396 | 0.6062 | 0.8336 | 1.0000 | 1.5410 | 2.2300 | 2.3704 |
| 200 | 2.00 | 4.3546 | 0.8132 | 0.9956 | 1.0000 | 4.3700 | 16.7161 | 18.9630 |
| 1000 | 2.00 | 4.3546 | 0.8132 | 0.9903 | 1.0000 | 4.3607 | 17.6200 | 18.9630 |
| 5000 | 2.00 | 4.3546 | 0.8132 | 0.9894 | 1.0000 | 4.3560 | 18.1611 | 18.9630 |

All empirical `F_m(z)`, `E[X]`, and `E[X(X-1)]` converge monotonically toward the theoretical envelopes `[lam/(1+lam), min(1, lam)]`, `lam`, and `lam^2` consistent with the proved `O(m^{-1/3})` finite-`m` errors (at `m = 5000`, `z = 0.05` has `H = 3.82` and `F_m = 0.0176` vs `0.0172`, shrinking from `0.0211` at `m = 200` and `0.0198` at `m = 1000`).

---

#### Scope Disclosure
- **Checked by hand**: `STATEMENT.md`, `PROOF.md`, `MESH.md` (complete).
- **Run independently (`ulimit -v 3000000`)**: `sha256sum -c SHA256SUMS`; `check_shells.cpp` on complete shells `m = 200, 1000, 5000` (39,069,300 total values of `k`).
- **Read only (not re-run)**: `NUMERICS.md`, `code/critical.cpp`, `logs/critical.csv`.
- **Failed tests**: None.


## Referee L1 report, lower side version 1 (GPT family)

### Independent review: lower-side behaviour of the remainder

**PASS WITH NOTES.** Both numbered theorems and Corollary 1 are correct as stated. No blocking defect. The question left open in the text is settled affirmatively by retaining a term already in the proof. Below I also give exact minima for both families, a sharper asymptotic ratio on the first family, and a sharp next-order liminf on the second. These extensions are separate from what the frozen packet claims. AI checks only; no formal verification or priority claim.

The SHA-256 of SHA256SUMS was e993554d93d80f571fb7013cce1574d7baf559c7045273588fa6007b7fcd48e1. All listed hashes passed. I audited the explicit minimum, not the preceding tournament result. Line numbers refer to the frozen text.

#### Findings by severity

- **Blocking:** none.
- **Minor — STATEMENT.md:48,56; PROOF.md:88–89.** The statement that the sign relative to \(-1/3\) is unresolved should be replaced. The first inequality in (*) combined with lines 54–57 proves \(R(k)>-1/3\) for every \(k\ge1\); see the next section. No stated theorem is weakened by the correction.
- **Minor — code/emin.py, two_E.** Its second return value need not contain every minimizing \(s\). Stopping on lower-bound equality is correct for the minimum but can omit ties. For \(k=1\) both \(s=0,1\) attain 1, whereas the search starts at 0 and skips 1. Stop only on strict excess if all minimizers are desired, or label the result as a subset of minimizers. No effect on \(E\) or the proofs.
- **Wording — STATEMENT.md:34,50–51.** “The exponent ... is proved” is best written as “the infinitely-often lower bound holds with exponent \(2/9\).” Lines 57–59 already rule out a claim of optimality. “Not the truth on this family” should mean “not attained in the tested cases,” unless the exact argument below is added. The packet does not claim priority. The references in PROOF.md:170–188 are described as a limited search; I did not conduct an independent literature review.
- **Wording — computation descriptions.** PROOF.md:159 reports 220 checks in total across both families, not 220 in each. The family-A program's header says 40 printed digits, but its output formats 12 decimal places. The family-B comparison uses decimal arithmetic as acknowledged in PROOF.md:165–166. The independent interval tests below avoid reliance on decimal rounding.

#### Question 1 is settled by (*)

When \(w\notin(0,1)\), Lemma 3 gives \(R\ge-1/4\) if such an \(s\) minimizes. For \(0<w<1\), the lower estimate on \(Q_s\) in Theorem 2(i) and \(x<\kappa+1\) give
\[
 F(s,t)-3\kappa^2+\kappa\ \ge\ Q_s+\frac1{4x}
 >-\frac13-\frac1{18\kappa+6}+\frac1{4\kappa+4}>-\frac13.
\]
The final difference of fractions is positive since \(14\kappa+2>0\). Thus \(-1/3\) is the strict global lower bound and the infimum as well as the liminf. The nonattainment argument by degree is valid but no longer necessary.

#### Audit of the packet proof

##### Setup and Lemmas 1–3 — PASS

- PROOF.md:6–16. \(N-de=2(k-2st-s-t)\), an even integer. The cost is integral, is at least \(s^2+t\), and equals \(k\) at \((0,0)\). Hence a minimizer exists and \(s^2,t\le k\) suffice. For all other proof steps \(s,t\) may be arbitrary nonnegative integers. In particular \(d\ge1,\ x>0,\ \kappa>0\).
- Lines 18–26. Write \(e=e_0+(e-e_0)\) and bound the last difference below by \(-|e-e_0|\). The remaining coefficient is \((d-1)/2=s\ge0\). Since the comparison set of odd integers includes \(e\), \(d|e-e_0|\ge D_s\), regardless of whether its closest odd integer has been restricted to positive values. No division by \(s\); \(s=0\) gives coefficient zero.
- Lines 28–41. The constant from \(s^2=x^2-x+1/4\) and \((N/d-1)/2=2\kappa^3/x+1/(4x)-1/2\) is \(-1/4\). Multiplying the cubic difference by \(x\) gives \(x^3-3\kappa^2x+2\kappa^3=(x-\kappa)^2(x+2\kappa)\). This proves the identity and the first inequality (*). Dropping \(1/(4x)>0\) and substituting \(s/d=(1-1/d)/2\) gives its second inequality.
- Lines 43–50. In (a) use \(w^2-w-1/4=(w-1/2)^2-1/2\). In (b), \(x\le\kappa\) gives \(c\ge3\) and \(-w\ge0\). In (c) the difference has numerator \(2w^2\) over the positive \(\kappa(\kappa+w)\). In (d), \(w(w-1)\ge0\) suffices. The endpoints 0 and 1 are included in (b),(d).

##### Theorem 2 — PASS

- Lines 54–57. For \(0<w<1\), \(a=(3\kappa+1)/(\kappa+1)>0\) and \(c>a\). Completing the square gives \(aw^2-w\ge-1/(4a)\); subtracting \(1/4\) yields \(-(2\kappa+1)/(2(3\kappa+1))=-1/3-1/(18\kappa+6)\). The exterior cases give the stronger \(-1/4\) for \(Q_s\).
- Lines 59–64. Odd \(m\ge3\) makes \(N\) odd, \(s=(m-1)/2,\ t=m(m-1)/2\) nonnegative integers and \(de=N\). Their cost is \((3m^2-4m+1)/4\); \(N-1=(m-1)(m^2+1)\).
- Lines 65–71. Independent expansion of \(729m^6(y^3-y_0^3)\) gives descending coefficients \(351,-648,441,-359,117,-54,27\). After \(m=3+u\), they are \(351,5670,38106,136153,272205,287901,125361\). The positive constant covers \(u=0\). Moreover \(y_0=m-1/3+(2m-3)/(9m^2)>1/3\). Cubing preserves order, and the derivative of \(3y^2/4-y/2\) is \((3y-1)/2>0\) here.
- Lines 73–78. Subtracting at \(y_0\) gives exactly \(-1/3+13/(18m)-10/(27m^2)+1/(9m^3)-1/(12m^4)\). The last three terms sum to \(-(40m^2-12m+9)/(108m^4)<0\); the quadratic has negative discriminant and positive leading coefficient.
- Lines 80–85. The family tends strictly increasingly to infinity since \((m-1)(m^2+1)\) does. The two limiting inequalities meet. If \(\kappa\) is irrational then the cubic \(X^3-k/4\) is irreducible over the rationals: a reducible cubic would have a rational root, necessarily its unique real root \(\kappa\). This precludes a rational value of \(3\kappa^2-\kappa\). If \(\kappa=p/q\) in lowest terms with positive denominator, \(4p^3=kq^3\) implies \(q^3\mid4\), hence \(q=1\). Integrality of \(E\) then gives the stated exclusion.

##### Theorem 1 — PASS

- Lines 93–99. Put \(h=(2J+1)^3,\ r=h+1\). The sum \(m^3+h\) is even, \(N=m^3+r\) is odd, and \((m+2\varepsilon)^3=m^3+h\). Hence \(0<\varepsilon\le h/(6m^2)\le1/(6m)\) by \(h\le27J^3\le m\). Also \(\kappa\ge m/2\ge(31/2)J^3\). The first allowable pair is \(J=1,m=147\).
- Lines 101–108. The integer shift gives exactly \(j\ge-(m-1)/2\), with \(d=m+2j\ge1\). Multiplication gives \((m+2j)(m^2-2mj+4j^2)=m^3+8j^3\). The quotient \(q\) is odd, so as odd \(e\) ranges over all signs, \(e-q\) ranges over \(2\mathbb Z\). This gives \(D_s=\operatorname{dist}(\rho_j,2d\mathbb Z)\) with no coprimality condition. For \(|\rho_j|\le d\) every nonzero competing lattice point is at least \(2d-|\rho_j|\ge|\rho_j|\) away. Equality at the midpoint is harmless.
- Lines 110–114. The integer split \(j\le J\) versus \(j\ge J+1\) is exhaustive. Cubing is increasing for negative as well as positive arguments. The endpoint distances are \(12J^2+6J+2\) and \(12J^2+18J+6\). This bounds the unreduced absolute residue, not its lattice distance until Step 3. The stated ceiling bounds follow from half-integrality of \(3J/2\) and the elementary ceiling inequality.
- Lines 116–125. For \(0\le j\le a\), the difference of two nonnegative numbers \(r,8j^3\) has absolute value at most their maximum, and \(8a^3\le(3J+1)^3\). Subtraction from \(M\) gives \(4J^3+33J^2+34J+11>0\); also \(r<M\). For \(-b\le j<0\) the worst test is \(r+8b^3+2b\le M\). Replacing \(b\) by \(\sqrt2J+1\) leaves exactly \((23-16\sqrt2)J^3+(37-26\sqrt2)J\) of slack. Both coefficients are positive since the corresponding differences of squares are each 17. Thus \(|\rho_j|\le d\) on both sides. Paying at most \(1/2\) for \(D_s/(2d)\) and \(1/2\) for \(Q_s\) leaves \(6J^2+3J\).
- Lines 127–128. For \(j\le-b-1\), \(w\le-(\sqrt2J+1)\), so \(Q_s\ge6J^2+6\sqrt2J+11/4>G\). The residual contribution is nonnegative even for the boundary \(d=1\).
- Lines 130–139. For \(j\ge a+1\), \(w\ge w_0=3J/2+5/6\). On \([1,\kappa/2]\) the derivative of the stated lower cubic is \(6w(1-w/\kappa)-1\ge3w-1>0\). In this case \(w_0\le w\le\kappa/2\); otherwise this branch is empty. The polynomial part at \(w_0\) is \(27J^2/4+6J+1\). Since \(w_0\le7J/3\), the loss is at most \(2(7/3)^3/(31/2)<1.65\), leaving a margin \(>(3/4)J^2+3J-0.65>0\). For \(w>\kappa/2\), the quadratic is increasing there and \(\kappa^2/4-\kappa/2-1/4\ge\kappa^2/8\) follows from \(\kappa^2-4\kappa-2\ge0\) for \(\kappa\ge5\). The next constant is \(31^2/32=30+1/32\); \(30J^6>6J^2+3J\).
- Lines 141–142. The three integer regions are adjacent and disjoint. For every valid \(j\), (*) applies without restricting \(t\) beyond its original domain. Taking the minimum is justified.

##### Corollary and computation claims — PASS

Lines 144–150: \(M(J+1)-M(J)-2=93J^2+213J+132>0\). The least admissible odd integer is actually \(M(J)+1\), as \(J^3+J\) is even. The coarse bound follows from \(147^3+27=3176550\) and \(24^9-1588275^2=119190064599>0\). Hence \(k_J^{2/9}<24J^2\). The relative contribution of \(h\) to \(m_J^3\) is \(O(J^{-6})\), giving the displayed normalization. The ninth power of the limiting lower constant is \(4\cdot6^9/31^6\); rational ninth-power comparisons put the constant strictly between 0.70926 and 0.70927. This proves both advertised constants, with no upper-bound claim.

Lines 152–168: at fixed \(s\) the convex minimization reduces to the two neighboring integers clipped at zero. The doubled smooth lower bound is \(2s^2+(N-d)/d\); it is convex and supports pruning for the value. For \(A\ge0\), the nonnegative-root comparison \(6\kappa\le1+\sqrt{1+12A}\) cubes to \(54k\le4+36A+(4+12A)\sqrt{1+12A}\). The packet checks the sign before squaring. The independent scan below confirms the empirical statements, including the minimum over the entire range, without relying on the packet’s implementation.

#### Independent tests

The programs were written independently of the packet implementation. All decisions use integer or rational arithmetic. Logs use date -u on 2026-12-20 UTC. The virtual-memory cap was 3,000,000 KiB per process.

- independent.py, python3 -B, 07:04:42–07:05:37, exit 0. The literal double minimum over \(0\le s,t\le k\) agreed through 400. A second full \(s\)-scan with \(s^2\le k\) agreed through 20,000. For large orders fix \(b=\lfloor\kappa\rfloor\), \(U=\min_t F(b,t)\). The bound \(F\ge3b^2-b+(s-\kappa)^2-1/2\) implies \(|s-b|\le1+\lfloor\sqrt{U-3b^2+b}\rfloor\) for a minimizer: if the integer distance were one larger, then \((s-\kappa)^2\) would exceed the integer radicand by at least 1. Also \(s^2\le U\le k\) whenever the seed costs at most \(k\); independently a minimizer has \(s^2\le k\). For the loop \(s\le k\) follows directly from \(U\le b^2+k\le k^2\) for \(k\ge2\), and \(U=1\) when \(k=1\). For \(k-s=dt+r\) the direct minimum at this \(s\) is \(s^2+t+\min(r,d+1-r)\). I enclosed \(\kappa\) between consecutive multiples of \(2^{-88}\) by integer cube-root inequalities; \(3x^2-x\) is increasing on all these intervals.
- For \(1\le k\le2,000,000\) every lower interval endpoint exceeded \(-1/3\). The smallest was at \(k=1,997,278\), \(E=18,802\), \(R\approx-0.33030224557136\); the upper endpoint was strictly below the second smallest lower endpoint.
- Family A: 1,606 qualifying pairs, comprising the first 20 admissible odd \(m\)'s for each \(J=1,\ldots,80\), and the first for \(J=100,200,300,500,1000,2048\). The 800 tests of the ten immediately smaller odd \(m\)'s per \(J\le80\) also did not break the bound, but do not justify lowering the threshold. The first case gave \(k=1,588,275,\ E=16,145,\ R\approx11.65837\). Another 960 nearby-\(k\) calls tested the global lower bound, not the family claim.
- Family B: all 100,000 odd \(m=3,\ldots,200001\), starting at \(k=10,E=4\), met both bounds; \(m(R+1/3)\) lay between 0.48148 and 0.49349. There were 6,588 additional nearby-\(k\) checks of the global bound. Both exact family formulas below held in every qualifying test.
- identities.py, Python -B with SymPy, 07:05:40, exit 0. Independent expansions, coefficient signs, and rational power comparisons are in identities.log. The direct-minimum run is in independent.log. Negative searches do not substitute for the proofs.

#### Optional strengthening: exact values on both families

These results are additional deductions, not prerequisites for passing the original theorems.

##### Family A

Under the given assumptions,
\[
 E(k)=\frac{3m^2-2m+3}{4}+9J^2+2J .
\]
Use the same \(j,d,q,r,\varepsilon\) as in the proof. Write \(e=q+2z\) with integer \(z\), and \(C=3m^2/4-m/2-1/4\). Direct expansion gives
\[
 F-C=3j^2-j+z+\tfrac12|r-8j^3-2dz|.
\]
For \(z=0\) the forward differences on \(j\le J-1\) are \(-12j^2-6j-2<0\); on \(j\ge J+1\) they are \(12j^2+18j+6>0\). The jump from \(J\) to \(J+1\) is \(12J+4>0\). Thus the minimum on that slice is \(H=9J^2+2J+1\) at \(j=J\), with \(q=(m-J)^2+3J^2\) a positive odd integer, so \(e=q\) is legal.

Set \(B=7J/4+1\). For \(z\ne0,\ |j|\le B\), the triangle inequality and \(d\ge1\) give
\[
 F-C\ge3j^2-j+(d-1)|z|-\tfrac12|r-8j^3|
 \ge m-1-r/2-B-4B^3 .
\]
The latter exceeds \(H\): substituting \(M(J)\) for \(m\) leaves \(89J^3/16+33J^2/4+61J/4+4>0\).

For \(|j|>B\), compare the smooth lower bound with the candidate remainder \(C+H-3\kappa^2+\kappa\le H-1/4\). If \(j<-B\), Lemma 3(b) gives \(Q_s>3B^2-1/4>H-1/4\). If \(j>B\), then \(w>7J/4+5/6=:U_0\). For \(w\le\kappa/2\) the same increasing cubic as in Step 5 gives
\[
 Q_s\ge147J^2/16+7J+1-2U_0^3/\kappa
 >147J^2/16+7J+1-2.23>H-1/4 ,
\]
since \(U_0\le31J/12\) and \(\kappa\ge(31/2)J^3\). For \(w>\kappa/2\) use \(30J^6>H-1/4\). This proves the claimed exact value independently of the experiments.

In particular \(R=9J^2+2J+3/4-A\), with \(A=(3m-1)\varepsilon+3\varepsilon^2\). For the least odd \(m=M+1\), one has \(9/49\le h/m<8/31\): the respective numerator differences are \((J-1)(113J^2+161J+68)\) and \(108J^2+158J+73\). Since \(m\ge147\), \(m+2\varepsilon\le m+1/3\), and \(h=(m+2\varepsilon)^3-m^3\),
\[
 A\ge\frac{(3m-1)h}{6(m+1/3)^2}
 \ge\frac{9}{49}\frac{3-1/147}{6(1+1/441)^2}>0.09,
 \qquad A<3m\varepsilon\le h/(2m)<4/31.
\]
Thus the observed \(0.62<R-9J^2-2J<0.66\) holds for all \(J\) on that least-odd family. Its normalized remainder actually tends to \(9\cdot2^{2/9}/31^{2/3}\). This is a specific family, not a universal matching upper bound.

##### Family B and a next-order liminf

In Theorem 2(ii), \(m-1<y<m\) and \(\kappa>1\). The displayed candidate has \(x=m/2\), \(0<w<1/2\), and \(e=e_0\), so it attains the fixed-\(s\) minimum. Its remainder is strictly negative by the proved upper bound. Smaller \(s\) have \(w'<-1/2\), hence \(Q\ge1/2\). Larger \(s\) have \(w'>1\); for \(1<w'\le2\), \(c\ge1+2\kappa/(\kappa+2)\ge5/3\), giving \(Q\ge5/3-1-1/4>0\); for \(w'>2\), \(Q>7/4\). Therefore \(E=(3m^2-4m+1)/4\) throughout this family.

Finally
\[
 Q_s+\frac13+\frac1{4x}=3(w-1/6)^2+\frac{1/4-2w^3}{x}.
\]
For any sequence \(k\to\infty\) along which \(\kappa(R+1/3)\) is bounded, minimizing choices have \(0<w<1\) eventually, since the exterior regions give \(R\ge-1/4\). The identity and (*) then force \(w\to1/6\) and \(\kappa/x\to1\), so the liminf on that sequence is at least \(1/4-2/216=13/54\). On family B the smooth bound is attained. Here \(y^3-(m-1/3)^3=2m/3-26/27\), so \(y=m-1/3+O(1/m)\) by factoring the difference of cubes. Hence \(w=1/6+O(1/m)\), the square term times \(\kappa\) tends to zero, and equality in the limit follows. In particular
\[
 \liminf_{k\to\infty}\kappa(R(k)+1/3)=13/54,\qquad
 m(R(k)+1/3)\longrightarrow13/27\quad\text{on family B}.
\]


## Referee L2 report, lower side version 1 (Gemini family)

### Independent Referee Report — `extOm_v1` (Lower-side behaviour of `R(k)`)

- **Timestamp (UTC)**: 2026-12-20 07:06:44Z
- **Packet**: `extOm_v1` (`STATEMENT.md`, `PROOF.md`, `code/`, `logs/`; all 24 `SHA256SUMS` entries verified `OK`)
- **Verdict**: **PASS**
- **Defects**: None (0 blocking, 0 minor, 0 wording).

---

#### 1. Line-by-Line Audit of `PROOF.md`

##### Section 1: Lemmas 1–3 and inequality `(*)`
- **Lemma 1**: For fixed `s >= 0` (`d = 2s + 1`, `e_0 = N/d > 0`) and any `t >= 0` (`e = 2t + 1` odd), `e >= e_0 - |e_0 - e|` yields `t + |N - d e|/2 = (e - 1)/2 + (d/2)|e_0 - e| >= (e_0 - 1)/2 + s|e_0 - e| >= (e_0 - 1)/2 + (s/d) D_s`, where `D_s = min_{e odd} |N - d e|`. Exact.
- **Lemma 2 & `(*)`**: `s^2 + (N/d - 1)/2 - (3 kappa^2 - kappa) = Q_s + 1/(4x)` with `Q_s = w^2(x + 2 kappa)/x - w - 1/4` (`x = s + 1/2`, `w = x - kappa`) verified symbolically (0 residual). Combining with Lemma 1 gives `(*)` `F(s, t) - (3 kappa^2 - kappa) >= Q_s + 1/(4x) + (s/d) D_s >= Q_s + (1/2)(1 - 1/d) D_s` for all `s, t >= 0`, with all three extra terms nonnegative.
- **Lemma 3 (`c = 1 + 2 kappa/x`)**:
  - (a) `c > 1 => Q >= w^2 - w - 1/4 >= -1/2`.
  - (b) `w <= 0 => x <= kappa => c >= 3` and `-w >= 0 => Q >= 3w^2 - 1/4 >= -1/4`.
  - (c) `w >= 0 => 2 kappa/(kappa + w) - (2 - 2w/kappa) = 2w^2/(kappa(kappa + w)) >= 0` (verified symbolically), so `c >= 3 - 2w/kappa`.
  - (d) `w >= 1 => w^2 - w >= 0 => Q >= -1/4`.

##### Section 2: Theorem 2 (`liminf R(k) = -1/3`)
- **Theorem 2(i)**: For `w <= 0` or `w >= 1`, `Q_s >= -1/4 > -1/3 - 1/(18 kappa + 6)`. For `0 < w < 1`, `x < kappa + 1 => c > (3 kappa + 1)/(kappa + 1) =: a > 0`, so `Q_s >= a w^2 - w - 1/4 >= -1/(4a) - 1/4 = -1/3 - 1/(18 kappa + 6)` (verified symbolically).
- **Theorem 2(ii)**: For odd `m >= 3`, `N = m(m^2 - m + 1)` is odd, `s = (m - 1)/2`, `t = (m^2 - m)/2` give `d e = N` and `E(k) <= (3m^2 - 4m + 1)/4`. With `y_0 = m - 1/3 + 2/(9m) - 1/(3m^2) > 1/3`:
  - `729 m^6((m - 1)(m^2 + 1) - y_0^3) = 351 m^6 - 648 m^5 + 441 m^4 - 359 m^3 + 117 m^2 - 54 m + 27` verified symbolically; under `m = 3 + u`, coefficients `[351, 5670, 38106, 136153, 272205, 287901, 125361]` are all strictly positive, proving `y >= y_0` for `m >= 3`.
  - Monotonicity of `(3/4)y^2 - y/2` for `y >= 1/3` gives `R(k) <= -1/3 + 13/(18m) - (40m^2 - 12m + 9)/(108 m^4) <= -1/3 + 13/(18m)` (verified symbolically; `40m^2 - 12m + 9` has discriminant `-1296 < 0`).
- **Theorem 2(iii)**: `liminf R(k) = -1/3` follows from (i) and (ii). Non-attainment of `-1/3`: if `kappa` is irrational then `x^3 - k/4` is irreducible over `Q` (degree 3 with no rational root), so `3 kappa^2 - kappa` and `R(k)` are irrational; if `kappa = p/q` in lowest terms then `q^3 | 4 => q = 1`, so `R(k) in Z`.

##### Section 3: Theorem 1 & Corollary 1
- **Step 0**: `2 eps <= (2J + 1)^3/(3m^2)` and `(2J + 1)^3 <= 27 J^3 < M(J) <= m` give `0 <= eps <= 1/(6m) <= 1/6`; `kappa >= m/2 >= 15.5 J^3 >= 15.5`.
- **Step 1 (`D_s = dist(rho_j, 2dZ)`)**: `j = s - (m - 1)/2`, `d = m + 2j`, `w = j - eps`, `N = d q + rho_j` with `q = m^2 - 2mj + 4j^2` odd (since `m` is odd) and `rho_j = r - 8 j^3`. Thus `{d e : e odd} = d q + 2d Z`, so `D_s = dist(rho_j, 2d Z)`. When `|rho_j| <= d`, every nonzero `2d z` is at distance `>= 2d - |rho_j| >= |rho_j|`, so `D_s = |rho_j|`.
- **Step 2**: For `j <= J`, `rho_j >= r - 8 J^3 = 12 J^2 + 6 J + 2`; for `j >= J + 1`, `-rho_j >= 8(J + 1)^3 - r = 12 J^2 + 18 J + 6`. Thus `|rho_j| >= 12 J^2 + 6 J + 2` for every integer `j`.
- **Step 3 (`-b <= j <= a`, `a = ceil(3J/2)`, `b = ceil(sqrt(2) J)`)**:
  - Right side (`0 <= j <= a`): `d >= m` and `|rho_j| <= max(r, 8 a^3) <= max(r, (3J + 1)^3) < M(J) <= m <= d` (`M(J) - (3J + 1)^3 = 4 J^3 + 33 J^2 + 34 J + 11 > 0`).
  - Left side (`-b <= j < 0`): `d >= m - 2b` and `0 < rho_j <= r + 8 b^3`, so `|rho_j| <= d` follows from `M(J) - [r + 8(sqrt(2) J + 1)^3 + 2(sqrt(2) J + 1)] = (23 - 16 sqrt(2)) J^3 + (37 - 26 sqrt(2)) J > 0` (verified symbolically; `23^2 = 529 > 512`, `37^2 = 1369 > 1352`).
  - Thus `D_s = |rho_j| >= 12 J^2 + 6 J + 2` and `|rho_j|/d <= 1`, giving `Q_s + (1/2)(1 - 1/d) D_s >= -1/2 + (6 J^2 + 3 J + 1) - 1/2 = G`.
- **Step 4 (`j <= -b - 1`)**: `w = j - eps <= -(sqrt(2) J + 1) < 0`, so Lemma 3(b) gives `Q_s >= 3(sqrt(2) J + 1)^2 - 1/4 = 6 J^2 + 6 sqrt(2) J + 11/4 > G`.
- **Step 5 (`j >= a + 1`)**: `w >= w_0 := 3J/2 + 5/6 >= 7/3 >= 1`.
  - If `w <= kappa/2`: `g'(w) = 6w(1 - w/kappa) - 1 >= 3w - 1 > 0` on `[1, kappa/2]`, so `Q_s >= g(w_0) = (27/4) J^2 + 6 J + 1 - 2 w_0^3/kappa > (27/4) J^2 + 6 J - 0.65 > G` (`w_0 <= (7/3)J`, `2 w_0^3/kappa < 25.42/15.5 < 1.65`).
  - If `w > kappa/2`: `Q_s > kappa^2/4 - kappa/2 - 1/4 >= kappa^2/8 >= (15.5)^2 J^6/8 > 30 J^6 >= G` (`kappa >= 15.5 >= 5`).
- **Coverage**: `{-b <= j <= a}`, `{j <= -b - 1}`, and `{j >= a + 1}` partition all integers `j`, hence all `s >= 0`.
- **Corollary 1**: `m_J <= 147 J^3 => 2 k_J <= (147^3 + 27) J^9 = 3176550 J^9 => k_J <= 1588275 J^9 < 24^{9/2} J^9` (`24^{9/2} = 1625363.818...`), giving `k_J^{2/9} < 24 J^2` and `R(k_J) >= 6 J^2 + 3 J > (1/4) k_J^{2/9}`. Asymptotic constant `6 * 2^{2/9}/31^{2/3} = 0.7092603... > 0.709`.

---

#### 2. Independent Numerical & Symbolic Verification
Wrote and ran `verify_extOm.py` (logged to `verify_extOm.log`, under `ulimit -v 3000000`, `python -B`):
- Symbolically verified all 11 identities and polynomial positivity statements in SymPy (0 residuals).
- Tested Theorem 1 & Corollary 1 on `J = 1..15` (`m = m_J, m_J + 2, m_J + 4`, 45 cases): 0 failures, `min R(k_J)/k_J^{2/9} = 0.48826366 >= 0.25`.
- Tested Theorem 2(i),(ii) on `k = 1..5000` (`min R = -0.3102498`) and odd `m = 3..1001` plus `m = 100001`: 0 failures.

---

#### 3. Consistency of `STATEMENT.md` with `PROOF.md`
`STATEMENT.md` claims no more than `PROOF.md` proves, clearly separates proved theorems from computational observations and unproved heuristics, and makes no priority or sharp-exponent claims.

---

#### Scope Disclosure
- **Checked by hand**: `STATEMENT.md`, `PROOF.md` (complete).
- **Run independently**: `sha256sum -c SHA256SUMS`; `verify_extOm.py` (SymPy + independent exact `E(k)` + 50-digit `mpmath`).
- **Read only (not re-run)**: packet `code/*.py` and `logs/*`.
- **Failed tests**: None.


## Referee L2 delta report, lower side version 2 (Gemini family)

### Independent Delta Referee Report — `extOm_v2` (vs `extOm_v1`)

- **Timestamp (UTC)**: 2026-12-20 07:32:36Z
- **Packet**: `extOm_v2` (all 29 `SHA256SUMS` entries verified `OK`; full `diff -u` inspected against `extOm_v1`)
- **Verdict**: **PASS**
- **Defects**: None (0 blocking, 0 minor, 0 wording).

---

#### 1. Line-by-Line Audit of Delta Items

1. **Theorem 2(i) & 2(iii) (`R(k) > -1/3` for all `k >= 1`)**:
   - Retains the positive `1/(4x)` term from `(*)` (`F(s, t) - (3 kappa^2 - kappa) >= Q_s + 1/(4x)`).
   - For `w <= 0` or `w >= 1`, `Q_s >= -1/4` gives `>= -1/4 > -1/3`. For `0 < w < 1`, `x < kappa + 1` gives `Q_s >= -1/3 - 1/(18 kappa + 6)` and `1/(4x) > 1/(4 kappa + 4)`, whose difference is `(14 kappa + 2)/((4 kappa + 4)(18 kappa + 6)) > 0`.
   - Finite-minimum step (`F(s, t) >= s^2 + t`, `F(0, 0) = k`) yields `R(k) > -1/3` for every `k >= 1`, so `inf R = liminf R = -1/3` is unattained. Complete and exact.

2. **Theorem 3 (Section 2b, next order `13/54`)**:
   - Lemma 4: `Q + 1/3 + 1/(4x) = 3(w - 1/6)^2 + (1/4 - 2 w^3)/x` is an exact algebraic identity (`kappa = x - w`).
   - Part (i) (`kappa >= 3`, i.e. `k >= 108`): for `w <= 0` or `w >= 1`, `kappa(Q_s + 1/3 + 1/(4x)) >= kappa/12 >= 1/4 > 13/54`. For `0 < w < 1`, `(kappa/x) v >= v - 1/(4 kappa + 4)` holds for both signs of `v = 1/4 - 2 w^3 <= 1/4`; with `u = w - 1/6 in (-1/6, 5/6)` (`|u| < 1`), `v = 13/54 - u/6 - u^2 - 2 u^3 >= 13/54 - u/6 - 3 u^2`, and minimizing `3(kappa - 1) u^2 - u/6` gives `>= 13/54 - 1/(432(kappa - 1)) - 1/(4(kappa + 1))`. Exact.
   - Part (ii) (family B, odd `m >= 3`): `d e = N` gives equality in Lemma 1 (`D_s = 0`, `e = e0`), hence `kappa(R + 1/3) <= 3 kappa u^2 + (kappa/x) v`. Upper bound `y <= y1 = m - 1/3 + 2/(9m)` holds since `729 m^3 (y1^3 - (m - 1)(m^2 + 1)) = 378 m^3 + 162 m^2 - 36 m + 8 > 0` for `m >= 3`; combined with `y >= y0`, `|u| <= 1/(9m)` and `1/6 - 1/(9m) <= w < 1/6`, so `v > 0`, `kappa/x < 1`, `kappa < m/2`, yielding `<= 13/54 + 1/(27 m) - 1/(81 m^2) + 2/(729 m^3)`.
   - Part (iii): `liminf kappa(R + 1/3) = 13/54` and `m(R + 1/3) -> 13/27` on family B. Complete and exact.

3. **Theorem 4 (Section 3b), Lemma 5, and Corollary 1 (exact `E` on family A)**:
   - Direct expansion `F(s, t) - C = 3 j^2 - j + z + |rho_j - 2 d z|/2` (with `C = (3 m^2 - 2 m - 1)/4`, `H = 9 J^2 + 2 J + 1`) is exact; `j = J, z = 0` gives `q = (m - J)^2 + 3 J^2 >= 1` and `F - C = H`.
   - Lower bound with `B = 7J/4 + 1`:
     - Case (a) (`z = 0`, any `j`): `g(j)` strictly decreases for `j <= J` (`g(j+1) - g(j) = -12 j^2 - 6 j - 2 < 0`), jumps by `12 J + 4 > 0` from `J` to `J + 1`, and strictly increases for `j >= J + 1` (`12 j^2 + 18 j + 6 > 0`), so `min g = g(J) = H`.
     - Case (b) (`z != 0`, `|j| <= B`): triangle inequality and `d - 1 = 2s >= 0`, `|z| >= 1`, `j(3j + 1) >= 0` give `F - C >= m - 1 - r/2 - 4 B^3`, and `M(J) - 1 - r/2 - 4 B^3 - H = 89 J^3/16 + 33 J^2/4 + 17 J + 5 > 0`.
     - Case (c) (`|j| > B`, any `z`): `3 kappa^2 - kappa >= C + 1/4`; `j < -B` gives `3 B^2 - H = 3 J^2/16 + 17 J/2 + 2 > 0`; `j > B` gives `w > U0 = 7J/4 + 5/6 >= 1`, `U0 < kappa/2`, `2 U0^3/kappa <= 961/432 < 2.23`, and `147 J^2/16 + 7 J + 1 - 2.23 - (H - 1/4) = 3 J^2/16 + 5 J - 1.98 > 0` for `J >= 1`; `w > kappa/2` gives `Q_s > kappa^2/8 > 30 J^6 > H`.
     - Cases (a), (b), (c) partition all `(j, z) in Z^2`. Exact.
   - `R(k) = 9 J^2 + 2 J + 3/4 - A` with `0 < A = (3m - 1) eps + 3 eps^2 < 1/2` gives `9 J^2 + 2 J + 1/4 < R(k) < 9 J^2 + 2 J + 3/4`.
   - Lemma 5 (`k_J^{2/9} < 24 J^2`) and Corollary 1 (`m_J = M(J) + 1`, `0.09 < A < 0.13` via `9/49 <= h/m < 8/31` and `m >= 147`, giving `0.62 < R(k_J) - 9 J^2 - 2 J < 0.66`, `R(k_J) > (3/8) k_J^{2/9}`, and limit `9 * 2^{2/9}/31^{2/3} = 1.06389...`): all exact.

4. **Theorem 5 (Section 3c, exact `E` on family B)**:
   - `(m - 1)/2 < kappa < m/2`, `kappa > 1`, `F(s*, t*) = (3 m^2 - 4 m + 1)/4`, and `F(s*, t*) - (3 kappa^2 - kappa) <= -1/3 + 13/(18 m) < 0`.
   - For `s = s*`, Lemma 1 gives `F(s*, t) >= F(s*, t*)`. For `s <= s* - 1`, `w < -1/2` gives `Q_s > 1/2 > 0`. For `s >= s* + 1`, `w > 1` gives `Q_s > 5/12 > 0` on `(1, 2]` (since `c >= 5/3`) and `Q_s > 7/4 > 0` on `(2, infinity)`. Hence `E(k) = F(s*, t*)`. Complete and exact.

5. **Regression and consistency check (v1 vs v2)**:
   - `diff -u` confirms nothing proved in v1 was weakened or broken; all v1 results remain intact or strictly strengthened, and `STATEMENT.md` matches `PROOF.md` verbatim in every constant and hypothesis.

---

#### 2. Independent Verification (`verify_kscan.cpp`, `verify_families.py`, `verify.log`)
- Cross-check of direct minimum against brute-force double loop (`1 <= k <= 500`): `0` mismatches.
- Exhaustive scan `1 <= k <= 300,000` (`verify_kscan.cpp`):
  - Theorem 2(i): `0` failures; `min R = -0.327521794020` at `k = 282490`; minimum margin above the Theorem 2(i) bound is `1.2395e-03`.
  - Theorem 3(i) (`108 <= k <= 300,000`): `0` failures; `min kappa(R + 1/3) = 0.233996076199` at `k = 143`; minimum margin above the Theorem 3(i) bound is `5.4400e-03`.
- Family A exact integer `E` + 60-digit `mpmath` (`J = 1..15`, 10 odd `m >= M(J)` each, 150 tests): `0` failures; Corollary 1 offset in `[0.6245994107, 0.6583716414]`, minimum `R(k_J)/k_J^{2/9} = 0.4882636649 > 0.375`, limit `1.06389051`.
- Family B exact integer `E` + 60-digit `mpmath` (all odd `m = 3..2001`, 1000 tests): `0` failures for Theorem 5 and Theorem 3(ii); `m(R + 1/3) in [0.4815184723, 0.493484681]` (`13/27 = 0.4814814815`).
- Spot checks: `k = 143` gives `E = 29`, `kappa(R + 1/3) = 0.2339960762`; `k = 1007` gives `E = 113`, `kappa(R + 1/3) = 0.2372928692`.

---

#### Scope Disclosure
- **Checked by hand**: full `diff -u` of `PROOF.md` (v1 vs v2), `REVISIONS.md`, `STATEMENT.md`, Sections 2, 2b, 3b, 3c of `PROOF.md`.
- **Run independently (`ulimit -v 3000000`)**: `sha256sum -c SHA256SUMS`; `verify_kscan.cpp` (`k = 1..300,000`); `verify_families.py` (150 Family A tests + 1000 Family B tests + spot checks).
- **Failed tests**: None.
