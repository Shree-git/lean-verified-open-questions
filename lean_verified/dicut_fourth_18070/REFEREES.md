# Referee and coordinator record: dicut_fourth_18070

## Coordinator record

- Statement file: `lean/Challenge.lean`, written by the coordinator on 20 December 2026 from the statements of item 237 and the locked statement file of item 236; the definitions `Tournament`, `arcsFrom`, `cutValue`, `partitionNumber`, `minPartition`, `E` are copied without change; new definitions `kappa` and `fourTerms`. Locked at 08:40 UTC after the first fidelity pass (sha256 4e88ad34b67e960c648c34c3c379036335cfef5e96c8f1f950f67dd67e95d6a1).
- Fidelity referee 1 (Gemini family): FAITHFUL, no issue. Fidelity referee 2 (Opus family): FAITHFUL WITH NOTES; the notes say what the file does not encode (sharpness, typical size, the exact formula as a separate theorem here, indexing by k instead of odd n, a loose upper constant). Both evaluated the four inequalities with their own exact programs (for example at k = 131,072 the lower slack of `E_gt` is exactly 1/3 and the upper slack of `E_le` is about 6,064). Reports below.
- Lean proofs: the lower bound (`src/Lemmas/Fourth/Lower.lean`) by the Opus-family author of the written lower-side note; the upper bound and the assembly (`UpperMesh.lean`, `UpperPhase.lean`, `Upper.lean`, `Assemble.lean`, `Main.lean`) by the GPT-family author of the written upper bound. The other sources are the 94 files of the Lean proof of item 236, unchanged (its `Main.lean` is here `Lemmas/Exact.lean`, byte-identical).
- Gate: the coordinator copied the project, put its own copy of the locked statement file in it and ran the strict gate (11:48 UTC, `lean/gate.log`): all seven checks PASS (lock, source scan, build, axioms, statement comparison, relock, comparator); the comparator in strict mode accepted the proof with these kernels in sequence: nanoda, the Lean paranoid kernel, lean4lean (43,720 declarations checked), nanoda, con-leche (43,723 declarations), con-ron (43,723 declarations), the Lean default kernel; run time 3 h 2 min (08:46 to 11:48 UTC).
- Coordinator read: `Main.lean` (each target is one application of a lemma), `Assemble.lean`, `Lower.lean` in full; the statements of the lemmas of the upper-bound modules (`eval`, `cost`, `mesh`, `drift_bound`, `select_int`, `dirichlet`, `length_bounds`, `phase`, `finish`, `scales`, `E_le_core`). A scan of the new files found no `sorry`, `native_decide`, `axiom`, `macro` or `unsafe`.
- Limits: AI checks only. The gate checks that the proof proves the locked statements; it does not check that the statements are the right ones.


## Fidelity referee 1 report (Gemini family)

### Statement Fidelity Report — `Challenge.lean` (Fourth-Order Term of `P(n)`)

- **Timestamp (UTC)**: 2026-12-20 08:38:44Z
- **Verdict**: **FAITHFUL**
- **Issues found**: None (0 blocking, 0 minor, 0 notes).

---

#### 1. Definitions vs Locked File and Source
- `diff -u` against the earlier locked `Challenge.lean` confirms that `Tournament`, `arcsFrom`, `cutValue`, `partitionNumber`, `minPartition`, and `E` (lines 27–60) are **byte-identical**.
- They match arXiv:2612.18070v1 (`main.tex`, lines 572–580 and 646–647): `Tournament n` models a tournament on `Fin n` (irreflexive, asymmetric, total); `arcsFrom` counts directed arcs from `X` to `Y`; `cutValue` is `min(e_T(X, X^c), e_T(X^c, X))`; `partitionNumber` maximizes `cutValue` over all subsets `X ⊆ Fin n`; `minPartition` minimizes `partitionNumber` over all `Tournament n`; and `E k` is `min_{s, t ∈ ℕ} (s^2 + t + |k - 2st - s - t|)`.

#### 2. Coercions, Exponents, Bases, and Precedence (`kappa`, `fourTerms`)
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

#### 3. Hypotheses, Non-Vacuity, and Junk Values
- `hk : 1 ≤ k` (in `E_gt`, `P_fourth_order_lower`) corresponds exactly to odd `n = 2k + 1 ≥ 3`. Non-vacuous.
- `hk : 64 ^ 3 ≤ 2 * k + 1` (in `E_le`, `P_fourth_order_upper`) is in `ℕ` (`k ≥ 131072`, `n ≥ 262145`, i.e. `c = n^(1/3) ≥ 64`). Non-vacuous.
- `E k` takes `sInf` of a nonempty subset of `ℕ` (witness `s = t = 0`, giving `k`), and `minPartition (2 * k + 1)` takes `sInf` of a nonempty range in `ℕ` (the transitive tournament witnesses `Nonempty (Tournament (2 * k + 1))`), so neither can evaluate to a junk value.
- `challenge_elab.log` confirms clean elaboration (`rc=0`) with only the expected four `sorry` warnings.

#### 4. Alignment of the Four Theorems and Constants
- Using `2 P(2k + 1) = k^2 + E(k)` and `fourTerms k = k^2 / 2 + (3 κ^2 - κ) / 2`:
  - `E_gt` (`-1/3`) divides by 2 and adds `k^2 / 2` to give `P_fourth_order_lower` (`-1/6`).
  - `E_le` (`+268 n^(1/4)`) divides by 2 and adds `k^2 / 2` to give `P_fourth_order_upper` (`+134 n^(1/4)`).
- Together, the four theorems faithfully state (a), (b), and (c) from `INDEX.md` with no gap and nothing weakened.

#### 5. Independent Numerical Evaluation (`check_numeric.py`, `check_numeric.log`)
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


## Fidelity referee 2 report (Opus family)

### Statement fidelity: lean2/Challenge.lean

Verdict: FAITHFUL WITH NOTES. No blocking issue. The notes below are P3 (informational) only.

File checked: `lean2/Challenge.lean`, sha256 `4e88ad34b67e960c648c34c3c379036335cfef5e96c8f1f950f67dd67e95d6a1`.
Its log `challenge_elab.log` reports four `sorry` warnings (lines 65, 70, 81, 87) and rc=0.

#### What I ran myself

- I diffed the block from `structure Tournament` to the line before `kappa` against `LOCK/Challenge.lean`, using the block up to its P_upper theorem.
  - The only difference is one added line: the docstring of `kappa`.
  - The definitions Tournament, arcsFrom, cutValue, partitionNumber, minPartition and E are byte-identical to the lock.
  - The earlier fidelity review checked these definitions against source lines 572-580 and 646-647, so that match still holds.
- `Fid2.lean` is a verbatim copy of Challenge.lean with `#print`/`#check` appended. It was elaborated with `lake env lean` in the sibling `lean` project, with pp.coercions, pp.coercions.types and pp.numericTypes set. The run took 15 s, gave rc=0 and the same four sorry warnings, and is recorded in `Fid2.log`.
- `slack.py` is my own program (mpmath at 50 digits).
  - It computes E(k) by direct minimum of s²+t+|k−2st−s−t|: over all s ≤ √k and t ≤ k for k ≤ 3000, and over s ≤ √k with the two optimal t for large k.
  - It computes P = (k²+E)/2. For n = 3, 5, 7, 21 it cross-checks P against the brute-force values 1, 3, 6, 52.
  - It asserts that P − fourTerms = R/2 to 1e-30. The output is in `slack.log`.

#### Checks

1. Definitions are identical to the lock (see above). E is sInf of a nonempty set of naturals and minPartition is sInf of a nonempty range, so there are no junk values. This is unchanged from the locked file and was verified there.
2. Elaborated forms, from the Lean output:
   - `kappa k = ((↑k:ℝ)/(4:ℝ)) ^ (1/3 : ℝ)`. This is rpow with a real exponent, and the base k/4 ≥ 0.
   - `fourTerms k` evaluates to the expression below. Every exponent 1/3, 2/3, 1/4 is a real division, and `^ (2:ℕ)` is npow on ℝ.

     `(↑(2k+1):ℝ)^(2:ℕ)/8 − (↑(2k+1):ℝ)/4 + (1/8:ℝ) + (3/8:ℝ)*(↑(2k):ℝ)^(2/3:ℝ) − (1/4:ℝ)*(↑(2k):ℝ)^(1/3:ℝ)`

   - Precedence is correct: (3/8)·x^{2/3} and (1/4)·x^{1/3}.
   - n−1 is written as the cast of the natural number 2k, so there is no truncated subtraction. All bases are nonnegative.
   - In E_gt, `(3:ℝ) * kappa k ^ (2:ℕ) - kappa k - (1/3:ℝ)`, so the −1/3 is a real number.
3. Hypotheses:
   - `(1:ℕ) ≤ k` (E_gt, P_lower) gives exactly odd n = 2k+1 ≥ 3.
   - `(64:ℕ)^(3:ℕ) ≤ 2k+1` (E_le, P_upper) is a Nat inequality. It is equivalent to k ≥ 131072, that is, odd n ≥ 64³, and it is satisfiable.
   - Nothing is vacuous.
4. Meaning, with κ = (k/4)^{1/3}, n = 2k+1, c = n^{1/3}:
   - (a) E_gt: 3κ²−κ−1/3 < E(k) for all k ≥ 1. This is INDEX "Lower side" R(k) > −1/3.
   - (b) E_le: E ≤ 3κ²−κ+268 n^{1/4}. This is R ≤ 268 c^{3/4}, since c^{3/4} = n^{1/4}, and c ≥ 64 ⇔ n ≥ 64³.
   - (c) P_lower and P_upper state −1/6 < P(n) − fourTerms ≤ 134 n^{1/4}, with P = minPartition. This is the INDEX "Consequence", for odd n ≥ 3 and odd n ≥ 64³ respectively.
   - Constant chain: (2k)^{2/3} = 4κ² and (2k)^{1/3} = 2κ give fourTerms = k²/2 + (3/2)κ² − κ/2. Since k²/2 = n²/8 − n/4 + 1/8, the formula 2P = k²+E gives P − fourTerms = R/2. So −1/3 ↦ −1/6 and 268 ↦ 134. This was confirmed numerically (assertion in slack.py).
5. Numerical slack (lhs/rhs gap; all inequalities true):

| k | n | E | P | E_gt slack | P_lower slack | E_le slack | P_upper slack |
|---|---|---|---|---|---|---|---|
| 1 | 3 | 1 | 1 | 0.7727 | 0.3864 | – | – |
| 2 | 5 | 2 | 3 | 1.2372 | 0.6186 | – | – |
| 3 | 7 | 3 | 6 | 1.7654 | 0.8827 | – | – |
| 10 | 21 | 4 | 52 | 0.1645 | 0.0822 | – | – |
| 131072 | 262145 | 3040 | 8589936112 | 0.3333 (R=0) | 0.1667 | 6064.15 | 3032.08 |
| 131073 | 262147 | 3041 | 8590067185 | 1.3178 | 0.6589 | 6063.18 | 3031.59 |
| 500000 | 1000001 | 7450 | 125000003725 | 0.3333 (R=0) | 0.1667 | 8474.91 | 4237.45 |

The lower bounds are tight to O(1): at k = 10 the slack is 0.16, and at perfect κ the slack is exactly 1/3. The upper bounds have a slack of about 268 n^{1/4}, which is the stated (non-sharp) constant. They are not trivially true, because the main terms are of order n² and κ² while the error term is O(n^{1/4}).

#### Issues

- P3: The INDEX sharpness claims (−1/3 and −1/6 sharp, the infinitely-often bound (3/16)k^{2/9}, typical size n^{2/9}) are not encoded. This is not required by the task.
- P3: The exact formula 2P(2k+1) = k²+E(k) is not stated as a theorem. The P theorems are stated directly on minPartition, so nothing is weakened. A proof of them will need that formula, or an equivalent, internally.
- P3: The results are indexed by k with n = 2k+1 rather than quantified over odd n. This is an exact reparametrization.
- P3: The upper-side constants are far from tight in the tested range (slack is about the full 268 n^{1/4}). This is a fact about the result, not about fidelity.
