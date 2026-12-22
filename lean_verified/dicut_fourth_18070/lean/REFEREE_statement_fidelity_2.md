# Statement fidelity: lean2/Challenge.lean

Verdict: FAITHFUL WITH NOTES. No blocking issue. The notes below are P3 (informational) only.

File checked: `lean2/Challenge.lean`, sha256 `4e88ad34b67e960c648c34c3c379036335cfef5e96c8f1f950f67dd67e95d6a1`.
Its log `challenge_elab.log` reports four `sorry` warnings (lines 65, 70, 81, 87) and rc=0.

## What I ran myself

- I diffed the block from `structure Tournament` to the line before `kappa` against `LOCK/Challenge.lean`, using the block up to its P_upper theorem.
  - The only difference is one added line: the docstring of `kappa`.
  - The definitions Tournament, arcsFrom, cutValue, partitionNumber, minPartition and E are byte-identical to the lock.
  - The earlier fidelity review checked these definitions against source lines 572-580 and 646-647, so that match still holds.
- `Fid2.lean` is a verbatim copy of Challenge.lean with `#print`/`#check` appended. It was elaborated with `lake env lean` in the sibling `lean` project, with pp.coercions, pp.coercions.types and pp.numericTypes set. The run took 15 s, gave rc=0 and the same four sorry warnings, and is recorded in `Fid2.log`.
- `slack.py` is my own program (mpmath at 50 digits).
  - It computes E(k) by direct minimum of s²+t+|k−2st−s−t|: over all s ≤ √k and t ≤ k for k ≤ 3000, and over s ≤ √k with the two optimal t for large k.
  - It computes P = (k²+E)/2. For n = 3, 5, 7, 21 it cross-checks P against the brute-force values 1, 3, 6, 52.
  - It asserts that P − fourTerms = R/2 to 1e-30. The output is in `slack.log`.

## Checks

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

## Issues

- P3: The INDEX sharpness claims (−1/3 and −1/6 sharp, the infinitely-often bound (3/16)k^{2/9}, typical size n^{2/9}) are not encoded. This is not required by the task.
- P3: The exact formula 2P(2k+1) = k²+E(k) is not stated as a theorem. The P theorems are stated directly on minPartition, so nothing is weakened. A proof of them will need that formula, or an equivalent, internally.
- P3: The results are indexed by k with n = 2k+1 rather than quantified over odd n. This is an exact reparametrization.
- P3: The upper-side constants are far from tight in the tested range (slack is about the full 268 n^{1/4}). This is a fact about the result, not about fidelity.
