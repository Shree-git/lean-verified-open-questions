# Referee and coordinator record: dicut_18070

## Coordinator record

- Author of the proof, the programs and the packet: GPT-family agent (the author of items 186, 190 and 191).
- Claim (packet version 1.3): for every odd n = 2k + 1, P(n) = (k² + E(k))/2 with E(k) = min over integers s, t ≥ 0 of s² + t + |k − 2st − s − t|; and P(n) = n²/8 − n/4 + (3/8)n^(2/3) − (1/4)n^(1/3) + O(n^(2/7)), with explicit constants for n ≥ 6²¹. See `INDEX.md`.
- Versions. The referees worked on version 1.0 (SHA-256 of PROOF.md: d5bab88b3188e4b75654e1db2c759cfba3639ab1f6001b637aa9cb8da596200f) and then on version 1.2 (SHA-256 of its SHA256SUMS: ff22790e11963219b26b480ae85debf8ca692797757cdf040233526cd5178e10). Version 1.3 (SHA-256 of its SHA256SUMS: 5327b88c6666af7a3bfba51eb094b363e5277ac1293b9c33019811da88b8f4fa) has wording changes only: `code/` and all outputs are byte-identical to version 1.2, and the coordinator read the full word-level diff of PROOF.md and STATEMENT.md. `packet/REVISIONS.md` lists all changes (R1 to R11).
- What the referees changed.
  - Version 1.0 had a FALSE sentence in its Corollary: "the n^(1/3) coefficient has no limit" (inferred from numerics for k < 10⁵). Referee 3 found that it is false and gave a proof that the normalized coefficient converges (E = 3κ² − κ + O(κ^(39/40)), in its report below). Referee 1 found the same defect independently and marked it P2. The coordinator did not find it in the first reading; the coordinator's exact samples up to k ≈ 10²¹ then showed the decay. The author deleted the sentence and proved Theorem F (its own elementary proof, with the better exponent). The exact formula was not affected.
  - Version 1.0 and its program `conds4.py` excluded a value of s by Lemma D before the hypotheses of Lemma B at that level were checked (referee 2; 16,188 pairs (k, s) in 101 ≤ k ≤ 33,000). The coordinator's first program had the same order. The repaired order (packet `conds5.py`, the referees' programs, the coordinator's program) has no failure.
  - Wording items: an inequality stated in the reversed direction in the sketch of Lemma A; a rounding slip (2.4104 written as 2.41); explicit statement of k ≥ 4D; nonemptiness remarks; a missing constant 1/4 in an example.
- Referee 1 (Opus family, cross-family): version 1.0 PASS WITH FIXES for the Theorem (wording only), P2 for the "no limit" sentence; version 1.2 PASS WITH FIXES (two wording items, applied in 1.3). It re-derived every step by hand, wrote its own programs for the upper construction (arc level, odd n ≤ 151), the numeric hypotheses (101 ≤ k ≤ 33,000) and the exhaustion (2 ≤ k ≤ 100), and replayed Theorem F with its own exact program on 252 samples. In its version 1.2 report it states that its version 1.0 report missed the order defect.
- Referee 2 (Gemini family, cross-family): version 1.0 PASS WITH FIXES (it found the order defect); version 1.2 PASS. Own programs for Section 6 (two) and for the exhaustion. Two paragraphs of its version 1.0 report (on Lemmas C and E) are loosely written; the coordinator did not rely on them.
- Referee 3 (GPT family, the same family as the author; added by the coordinator because the claim is large): version 1.0 PASS WITH FIXES for Lemmas A, B, E and the Conclusion, FAIL for the "no limit" sentence; version 1.2 PASS (four wording items, applied in 1.3). It re-derived Lemma A from scratch and ran an exact search for a counterexample: all 3,393,287,658 realizable score lists with at most five distinct out-degrees for the 18 odd orders 27 ≤ n ≤ 61, and 139,926 further lists from local walks. No list is below the formula; the formula is attained at each order. This is a restricted search, not a proof.
- Coordinator checks: `referee/coordinator/README.md`.
- In the copies of the reports below, internal agent names were replaced by "the referee" or "the author", and compiled binaries were removed from `referee/`.


## Referee 1 report, version 1.0 (Opus family)

### Referee 1 report: dicut_18070 (exact P(n) for odd n)

Referee: the Opus-family referee. Started 2026-12-20 02:08Z, finished 02:39Z (times from `date -u`).
Packet checked: PROOF.md (sha256 d5bab88b3188e4b75654e1db2c759cfba3639ab1f6001b637aa9cb8da596200f) and STATEMENT.md (sha256 7b3c53aa8fbd5923fd3f1a43a1e3e7d64585558b426b7e54b8abb27fd3c0ddf2). I did not edit any packet file.
These are AI checks only. Nothing was published.

#### Verdict

The Theorem P(n) = (k^2 + E(k))/2 holds for all odd n: PASS WITH FIXES. All fixes are wording only (P3).
The Corollary also passes with fixes. Its liminf claim and its bounds on c_n are proved, but the sentence "the n^{1/3} coefficient has no limit" is not proved and may be false (P2, see Section 8).

| Section | Verdict |
|---|---|
| 1 Reduction and hypothesis (H) | PASS |
| 2 Upper construction, including sigma = -1 | PASS |
| 3 Lemma A | PASS |
| 4 Lemma B | PASS |
| 5 Lemmas C, D, E and the Conclusion | PASS |
| 6 Numeric hypotheses and the range k >= 32000 | PASS WITH FIXES (P3-1, P3-2) |
| 7 Exhaustion for 2 <= k <= 100 | PASS |
| 8 Asymptotics | PASS WITH FIXES (P2-1) |

#### What I re-derived by hand

##### 1. Reduction

- I re-derived e(X,Y) - e(Y,X) = 2S(X) and |X|(n-|X|) = k(k+1) - h(h+1).
- Parity: E is congruent to k mod 2, and every 2C is even. So a counterexample satisfies 2P <= k^2 + D with D = E - 2. That is exactly (H): |S| >= nu_h = (k - D_h)/2 at sizes k-h and k+1+h.

##### 2. Upper bound (focus 4a)

- I checked the out-degrees of the construction. Selected R vertices have out-degree lambda + 2s = k + s. Unselected X_R vertices have lambda + 2s + 1. Unselected Y_R vertices have lambda - 1 + 2s + 1 = k + s. Selected Y_R vertices have k + s - 1.
- The selection exists. When sigma = -1 the construction needs 2e <= (2s+1)t.
- The minimizer claim is correct, and slightly stronger than stated: every minimizer with sigma = -1 has e <= s. If e >= s+1, moving to (s, t-1) changes the cost by -1 + |2s+1-e| - e < 0. Such a minimizer also has t >= 1.
- Case i <= s: S >= st - hs - [sigma=-1]e, which reduces to (s-h)^2 - (s-h) >= 0. Case i >= s+1: S <= -(st + s + hs - [sigma=-1]e) <= 0, which reduces to s + s^2 + h^2 + h + 2hs >= 0. Both hold, and both use k = 2st + s + t + sigma e. The case i <= s needs no sign condition on S, since |S| >= S.

##### 3. Lemma A (required point 1)

I compared Lemma A with cuts_all_18070 NOTE.md, sections "The dummy zero and the gaps" and "Signs of the central layers".

- Those sections use only three facts. First, (H) at sizes k and k+1 with nu = (k - D)/2. Second, B = k - D > D, which is the same as k >= 2D + 1. Third, D >= 0. They use k >= 2D + 1 in three places: "two breaks on one side need 2B > k"; "a <= 2D+1 <= k" in the one-break case; and m >= 2k + 1 - 4D - 2 >= 1 in the two-break case.
- The parameter fact 5k - 2D >= (D+1)^2 in (2) of the earlier note is not used in these sections. D enters only through B, so it is a free parameter.
- The reversal step negates every score and preserves (H), because (H) is stated with |S|.
- (A1) follows from low scores <= -B, i.e. d+ <= D, and from internal arcs; this also gives a <= 2D+1.
- (A2) is "a - b = 2s + 1", proved in both the one-break and the two-break case. It gives 2s + b <= 2D and m = 2(k - s - b).
- (A3): each middle z satisfies z >= l - D >= -D. With two breaks, z <= D - h <= D.
- (A4) is (3) of the earlier note, stated for both real sizes (insert or omit the dummy).
- (A1)-(A4) are exactly what the earlier argument gives.

##### 4. Lemma B

- Good middles satisfy |z| < 2 nu_h, by (A3) and (B1).
- The b = 0 bad-count argument is correct. The (k+1)-set has index s+1, and S >= -(s+1)k + (k-s)(k-D_h) > 0 contradicts (A4).
- Counts of good middles. Size k-g: M\X has k - s - 2b + g + 2q members, at least g of them good. Size k+1+g: X has at least g good middles. For b > 0 this uses k >= s + 2b. For b = 0 it uses at most k-s-1 bad middles.
- The stepping argument is correct. Each intermediate size k-g' or k+1+g' has |S| >= nu_{g'} >= nu_h, and each step changes S by less than 2 nu_h. So the sign cannot flip, and the endpoint contradicts (A4).
- Complementation maps index s+1 to index s, and the size range is closed under complements.

##### 5. Lemmas C, D, E and the Conclusion

- Section 5 (i), (ii): the s smallest lows have sum <= s l and <= s lambda_{s+1}. The s+1 largest lows have sum >= (s+1) l and >= (s+1) lambda_{s+1}, using a - s >= s + 1.
- Lemma C:
  - Index ranges: c = k-s-h gives size k-h, and c' = k-s+h gives size k+1+h. c' <= m is equivalent to k >= s + 2b + h.
  - Expanding gives (k-s)(k-D_h) <= (k-l)(k-s-h(2s+1)). This is exactly 2hs <= D + h^2.
- Lemma D: l* simplifies to [k(D - s^2) - s D_s]/(k - 2s^2 - 2s), and b <= 2(l* - s) because l >= s + b/2.
- Lemma E:
  - p = k - 2s <= m and k <= m both follow from k >= 2s + 2b. m - k = p - 2b >= 0, and the term counts are k - 2b and p - 2b. Delta <= D_s - l.
  - The U-branch: z_p >= s+1 by integrality, and the U-coefficient -(p-2b) is <= 0.
  - The V-branch: z_{m-k+1} <= s-1, and V >= U >= W. Both expansions match (U) and (V).
- Conclusion:
  - From beta(p) <= ps: nu_s <= st - s^2, which needs nu_s > 0, so t > s >= 1, and s = 0 is impossible.
  - From tau(k) >= ks: nu_s <= k - (s+1)(t+s).
  - Substituting 2 nu_s = k - D - s^2 - s gives D >= s^2 + t + |k - 2st - s - t| >= E with integer t >= 0. This contradicts D = E - 2.

##### 6. Logical order of the numeric hypotheses (required point 3)

There is no circular use of b*.

The actual b of a counterexample is known a priori only to satisfy b <= 2D - 2s. Lemmas B, C and D need k >= s + 2b and k >= 2s + 2b for that actual b. The check covers this, but only indirectly:

- In code/conds4.py, s = 0 is always in the loop. There l* = D and b* = 2D, so the check k >= 2s + 2b* is exactly k >= 4D.
- Since k >= 4D, every a-priori b <= 2D - 2s gives 2s + 2b <= 4D - 2s <= k. Lemma D therefore applies to the actual b, and only then is b <= b* used.
- (N2) uses only the a-priori bounds s <= D and s + 2b <= 4D, plus the worst case s = D for (B2) when b = 0.
- In the analytic range, k = 4 kappa^3 is much larger than 4D, which is at most 12.8 kappa^2.

The text of (N4) reads as if b <= b* were known first. See P3-2.

##### 7. The bound Z in the exhaustion

- Z bounds the least S over sets with the given profile: lows z = lambda - k, highs z = k - d-, and M0 = (a-b)k - L0 + H0.
- The balancing bound (sum of the t smallest entries <= tv + max(0, t - r + u)) was checked by brute force in fcheck.py: 51,687 cases, 0 violations.
- The exhaustion is a valid relaxation: it excludes only tuples that cannot occur.

##### 8. Asymptotics

- I re-derived psi(s) <= the s-term, the identity F(x) - 3 kappa^2 = (x - kappa)^2 (x + 2 kappa)/x, E >= 3 kappa^2 - kappa - 1/2, E <= 3 kappa^2 + 1 + O(1/kappa), the family k = 4m^3 + 6m^2 + 3m with E <= 3 kappa^2 - kappa - 1/4 + O(1/m), and the translation c_n = (theta - 1)/4 + o(1).
- Hence c_n lies in [-1/4 - o(1), o(1)], and liminf c_n = -1/4. Both are proved.

#### Section 6 constants (focus 4b)

I rechecked every constant at kappa >= 20, i.e. k >= 32000, where all the bounds are monotone in kappa:

- D < 3 kappa^2 + 3 kappa + 1 <= 3.2 kappa^2, which needs 3 kappa + 1 <= 0.2 kappa^2.
- h1 <= 1.789 kappa + 1 <= 1.84 kappa (at kappa = 20, 1.022 kappa >= 1 holds), and D_{h1} <= 6.586 kappa^2 + 1.84 kappa <= 6.7 kappa^2.
- 3.84 kappa^3 x 3.665 kappa^3 > 3.21 kappa^2 x 4 kappa^3.
- s* <= 1.789 kappa + 0.5 <= 1.82 kappa.
- s^2 + s <= 3.42 kappa^2, D_s <= 6.62 kappa^2, and k/(k - 2s^2 - 2s) <= 1/(1 - 1.71/kappa) = 1.0935 <= 1.094.
- (U): (k - 2s - 2b)/k >= 0.837 >= 0.79, nu_s >= 1.8345 kappa^3, and 0.79 x 1.83 = 1.4457 >= 1.44.
- (V): I re-expanded LHS - RHS and it matches the stated formula. 0 <= W <= s+1 holds, the remaining terms are >= -4b >= -8D, and (3/2)(k - D_s) - 8D >= 6 kappa^3 - 35.53 kappa^2.
- Rounding slip: s l* <= 2 (D/3)^{3/2} x 1.094 <= 2(3.2/3)^{3/2} x 1.094 kappa^3 = 2.4104 kappa^3, which is larger than the stated 2.41 kappa^3. The conclusion survives: LHS - RHS >= (6 - 1.78 - 2.4104) kappa^3 = 1.8096 kappa^3 > 0. This is P3-1.
- I found no other slips. The step "(s - 1) l <= s l*" is valid since l >= 0.

#### Programs I wrote and ran (all in this folder)

| Program | What it does | Result |
|---|---|---|
| upper_arc.py | Builds the Section 2 tournament at arc level for every odd n <= 151, using W circulant, R as circulant minus one vertex, and groups. It asserts the matrix is a tournament. It computes P(T) from the arc out-degrees by an all-sizes subset-sum DP (my own code). It also checks the identity d = 2 sum z on random subsets by direct arc counting. | 75/75 orders give 2P = k^2 + E, including 8 orders with sigma = -1 (n = 73, 83, ..., 143). Log: upper_arc.log. |
| upper_all.py | Builds the tournament for every minimizer (s,t) for which the construction is defined, for n <= 101. For n <= 19 it computes P(T) exhaustively over all 2^n subsets by direct arc counting. It also checks that every k <= 200000 has an admissible minimizer. | 89 builds (20 with sigma = -1), all equal to the formula. The arc-level exhaustion agrees for n <= 19. Every k <= 200000 has an admissible minimizer. Log: upper_all.log. |
| conds_ref.py | My own exact (Fraction) checker for (N1)-(N6). It also checks the a-priori conditions for Lemma D for all b <= 2D - 2s and k >= 4D. In full mode it checks every integer b without the corner shortcut. E is cross-checked against the double-min definition for k <= 400. | Full mode: 0 failures for 101 <= k <= 3000. Corner mode (bilinear, with fallback): 0 failures for 3001 <= k <= 33000. 56 failures for k <= 100 (expected; that range is covered by Section 7). Logs: conds_ref*.log. |
| exh_ref.c | My own C re-implementation of the Section 7 summary exhaustion, written from the PROOF text, with E cross-checked against brute force. | survivors = 0 for every 2 <= k <= 100. The tuple counts match the author's (k = 100: 14,577,124). Log: exh_ref.log. |
| fcheck.py | Brute-force check of the balancing bound. | 0 violations in 51,687 cases. Log: fcheck.log. |
| theta_scan.py | Computes exact E on windows of k (s-window justified by convexity of psi; cross-checked against the full E) and reports theta = (E - 3 kappa^2 + kappa)/kappa. | See Section 8 below. Logs: theta_small.log, theta_scan.log, theta_wide.log. |

The author's code was read but not rerun. I relied on none of it.

#### Section 8 (focus 4c): liminf proved, "no limit" not proved

On 10^4 <= k < 10^5, theta lies in [-0.0221, 0.9910], which reproduces the author's figure exactly. The maximum of theta then shrinks steadily as k grows:

| k range | Number of k | Approx. kappa | Max theta |
|---|---|---|---|
| [10^5, 1.1·10^6) | 10^6 | 29 | 0.956 |
| [10^6, 2·10^6) | 10^6 | 63 | 0.916 |
| [10^7, +10^6) | 10^6 | 136 | 0.811 |
| [10^8, +3·10^7) | 3·10^7 (about 30 kappa-units) | 292 | 0.682 |
| [10^9, +10^6) | 10^6 | 630 | 0.601 |
| [10^10, +3·10^7) | 3·10^7 (more than one kappa-unit) | 1357 | 0.462 |
| [10^11, +10^6) | 10^6 | 2924 | 0.174 |

A heuristic explains the trend. E - 3 kappa^2 + kappa is about min over s of (3y^2 - y + rho_s), where y = s + 1/2 - kappa and rho_s is a rounding cost of size up to s. To have theta >= c, about sqrt(kappa) consecutive rounding costs must all be large at once. Treating them as independent, this has probability about exp(-a sqrt(kappa)), while there are only about kappa^2 values of k per kappa-unit. If this is right, theta tends to 0 and c_n tends to -1/4, so c_n would have a limit.

This is numerics plus a heuristic, not a disproof. But the claim as written is unproved:

- "In particular the n^{1/3} coefficient has no limit" (PROOF.md Corollary) has no proof. The packet gives only numerics for k < 10^5.
- "Numerically c_n oscillates over almost all of [-1/4, 0]" and "limsup numerically close to 0" describe only k < 10^5. At larger k they are contradicted by the table above.

#### Findings

##### P2-1 (PROOF.md Corollary and Section 8): unproved, possibly false claim

Replace "numerically c_n oscillates over almost all of [−1/4, 0] (Section 8). In particular the n^{1/3} coefficient has no limit, and the exact formula above is the complete answer to the source's open sentence (line 674) for odd n." with:

> "For k < 10^5, c_n numerically takes values across most of [−1/4, 0], but the maximum of θ_k observed on long windows decreases as k grows (about 0.46 near k = 10^{10}). Whether c_n converges, possibly to −1/4, is open. The exact formula above determines P(n) for every odd n."

In Section 8, replace "So c_n ∈ [−1/4, 0] asymptotically, with liminf −1/4 proved and limsup numerically close to 0 (not proved to equal 0)." with:

> "So −1/4 − o(1) ≤ c_n ≤ o(1) and liminf c_n = −1/4 are proved. The limsup is not determined; the window maxima of θ decrease with k (referee scans up to k ≈ 10^{11}), so c_n → −1/4 is not excluded."

##### P3-1 (Section 6, (V) paragraph): rounding slip

Replace "≤ 2(D/3)^{3/2}·1.094 ≤ 2.41κ³, while 35.6κ² ≤ 1.78κ³. So LHS − RHS ≥ 1.8κ³ > 0." with:

> "≤ 2(D/3)^{3/2}·1.094 ≤ 2.411κ³, while 35.6κ² ≤ 1.78κ³. So LHS − RHS ≥ 1.80κ³ > 0."

##### P3-2 (Section 6, (N4)): make the a-priori use of k >= 4D explicit

After the (N4) bullet insert:

> "(Lemma D is applied to the actual b, which a priori satisfies only b ≤ 2D − 2s. Its hypotheses k ≥ 2s + 2b and (B2) hold for all such b because k ≥ 4D; in conds4.py this is the s = 0 instance of (N4), where b* = 2D. Only after Lemma D is b ≤ b* used.)"

##### P3-3 (Section 2): optional strengthening

Replace "Minimizers can be taken with e ≤ s and t ≥ 1 when σ = −1" with:

> "Every minimizer with σ = −1 has e ≤ s and t ≥ 1"

The argument given there already proves this stronger form.

#### Read only (not independently checked)

- STATEMENT.md's quotations of the source (Theorems 1, 4, 5, Lemma 16, line 674). Not re-fetched.
- The author's brute-force tables for n <= 25 (pn.cpp, arc.cpp, realize.py). Not rerun; my own exhaustive arc check covers only n <= 19.
- The author's conds4.py: read, used only for the logic in required point 3, and not rerun.

#### Rerun

Run these from this folder, each under `ulimit -v 3000000`:

- `python3 -B upper_arc.py 3 151`
- `python3 -B upper_all.py`
- `python3 -B conds_ref.py 101 3000 full`
- `python3 -B conds_ref.py 3001 14000 corners`, and likewise for 14001-21000, 21001-27000 and 27001-33000
- `gcc -O2 -o exh_ref exh_ref.c && ./exh_ref 2 100`
- `python3 -B fcheck.py`
- `python -B theta_scan.py W K...` (requires numpy)

## Referee 1 report, version 1.2 (Opus family)

### Referee report on packet_v1.2 (delta review): P(n) of tournaments, odd n

AI checks only. Independent referee. Written 20 Dec 2026, 02:41Z–02:47Z (times from date -u). The v1.0 report (REPORT.md) is unchanged. Programs for this report are in v12/.

#### Overall verdict

PASS WITH FIXES. Theorem F and its Corollary are correct as written: I re-derived every step and constant, and an exact replay found no false step. The only fixes are two minor (P3) wording points listed at the end.

| point | verdict |
|---|---|
| 1. Theorem F and Corollary; removal of the "no limit" claim | PASS |
| 2. Section 6 order, Remark, code/conds5.py | PASS |
| 3. Appendix A (Lemma A) and Appendix B (balancing lemma) | PASS |
| 4. Rest of the diff against v1.0 | PASS WITH FIXES (P3-a) |
| 5. Own replay of Steps 3–6; Corollary chain | PASS |

#### Integrity

`sha256sum -c SHA256SUMS` in packet_v1.2: every file OK. The hashes match the task: SHA256SUMS ff22790e1196…, PROOF.md 238515fc3687…, STATEMENT.md 0ee61103919f…. The v1.0 files beside the packet were not modified.

#### Point 1: Theorem F (Section 8)

I checked every step by hand.

- (F1): the s-term s² + q + min(r, 2s+2−r), with k − s = q(2s+1) + r, is at most g + (2x+1)‖f‖, with g = s² + f and x = s + 1/2. In the other direction, g − 3κ² + κ = (x−κ)²(x+2κ)/x − (x−κ) − 1/4 + 1/(4x) ≤ 3(x−κ)² for x ≥ κ ≥ 1. Valid.
- (F2): f = n/(2d) − 1/2 with d = 2s+1, and f̃ = f − 2s² gives f̃'' = 4((c/d)³ − 1). On y = s − s_c ∈ [Y, 2Y] (so d = c(1+η'), η' ∈ [2Y/c, 4Y/c]), 24Y/(ce) ≤ −f̃'' ≤ 48Y/c, with e = (1+η)³ and η = 4Y/c = 3/u⁴. Valid.
- Existence of s*: f̃' is decreasing on [s_c+Y, s_c+1.5Y] and drops by at least Λ₀ = (Y/2)ω₋ = 12Y²/(ce). With q = ⌈1/Λ₀⌉, Λ₀ ≥ 1/q, so the interval [f̃'(b), f̃'(a)] contains some p/q. Valid.
- Mean value step: A_{t+1} − A_t = f̃(s_t+q) − f̃(s_t) − p = q(f̃'(ξ_t) − f̃'(s*)) since p = q f̃'(s*), with ξ_t − s* ∈ [qt, qT+1] (since s₀ = ⌈s*⌉ ∈ [s*, s*+1)). The range stays inside [Y, 2Y] by (M1). Hence the step lies in [−q(qT+1)ω₊, −q²tω₋], and A₀ − A_T ≥ q²ω₋(T−1)²/2 ≥ 1 by the choice of T. Monotone descent with steps ≤ 2δ (by (M2)) and total drop ≥ 1 passes within δ of an integer. Also ‖f(s_t)‖ = ‖A_t‖, because A_t − f(s_t) is an integer. Valid.
- (M1) and (M2): valid given the Step 5 constants.
- Step 5 numbers, recomputed in v12/constants.py with exact rationals and 50 digits:

| constant | stated | computed |
|---|---|---|
| 1/Λ₀ = ue/(12β²) | 12β² = 6.75 | 27/4 |
| e₀ = (1+3/6⁴)³ | < 1.00697 | 1.0069605… |
| q₁ = e₀/6.75 + 1/6 | < 0.31585 | 0.3158460… (margin 4e-6) |
| l₁ = 2q₁/6 + 1/36 + √e₀/3 | < 0.46756 | 0.4675512… (margin 9e-6) |
| 36q₁l₁ | < 5.32 | 5.3164 |
| (2/ω₋)^{1/2} | u²√e/3 | confirmed algebraically |

- Step 6:
  - y₁ = 1.125 + l₁/6 = 1.2029267 < 1.20293. The margin is small (3e-6) but positive.
  - τ = c/2 − κ ∈ [0, 1/6] by the mean value theorem for the cube root: c − (2k)^{1/3} ≤ 1/(3(2k)^{2/3}) ≤ 1/3.
  - x ≥ κ since 2κ = (2k)^{1/3} ≤ c, and s ≤ k.
  - The final bound F(u) = [3(y₁+1/(6u³))² + 3(1+2y₁/u⁴+1/u⁷)]/(1/2 − 1/(6u⁷)) equals 14.70456 at u = 6. Every u-term decreases in u, so F(u) < 14.71 for all u ≥ 6. With the rounded brackets as printed (1.20371, 1.00186, 0.49999) the value is 14.70496 < 14.71. Then θ ≤ 14.71/u ≤ 15/u.

The Corollary chain is exact, including n−1 against n. With n − 1 = 2k and 2κ = (2k)^{1/3}:

- n²/8 − n/4 + 1/8 = k²/2, (3/8)(n−1)^{2/3} = (3/2)κ² and (1/4)(n−1)^{1/3} = κ/2.
- So P(n) − bracket = (E − 3κ² + κ)/2 = θκ/2, using P(n) = (k² + E)/2.
- Lower bound: E ≥ 3κ² − κ − 1/2 (proved in Section 8 from ψ(s) = s² + (k−s)/(2s+1) ≥ 3κ² − κ − 1/2) gives ≥ −1/4.
- Upper bound: θκ/2 ≤ (15/u)(κ/2) ≤ (15/4)u⁶ = (15/4)n^{2/7}, using κ ≤ c/2 = u⁷/2.
- Replacing n−1 by n changes the bracket by O(n^{−1/3}), which is absorbed into O(n^{2/7}).

The "no limit" claim is gone. I searched PROOF.md, STATEMENT.md and README.md for "no limit", "oscillat", "limsup", "not converge" and "does not converge". The only hits are:

- STATEMENT.md line 45, which now says the fourth-order term "does not oscillate" and points to Theorem F;
- REVISIONS.md R5 and R8, which describe the deletion.

No trace of the false claim remains.

#### Point 2: Section 6 order and code/conds5.py

I read code/conds5.py line by line against the text. The order is (N1), then (N0) k ≥ 4D, then (N2) (s* from Lemma C at admissible levels, worst case s = D for (B2) at b = 0). Then, for each s ≤ s*, it checks (N3): k > D + D_s, (k−s)(k−D_s) > (s+1)k, and k − 2s² − 2s > 0. Only after that does it compute l*, skip, bound b by b*, and check (N5)/(N6). This matches the text.

The corner test for (N5)/(N6) is sound, because U and V are bilinear in (b, l) on the box. The per-b fallback may test l = s + b/2 > l*. That can only cause a false failure, never a false pass.

The Remark checks out by hand. (N0) gives D ≤ k/4, and k > 2s² + 2s gives s² + s < k/2, so D + D_s < k. For k ≥ 101, (k−s)(k−D_s) > (k−s)k/4 ≥ (s+1)k, since k ≥ 5s+4.

What I ran:

- `python3 -B conds5.py 101 20000`: fails 0, skipped 10008, perb 530, N2_fallback 0. This matches the packet output.
- The packet output for 20001..33000 (fails 0, skipped 6180) I only read.
- My own independent checker from the v1.0 review (conds_ref.py, logs beside this report) already used the repaired order. It checks the Lemma B hypotheses at level s and k ≥ 2s + 2b for every a-priori b before the skip, and found 0 failures on 101..33000.

A correction to my v1.0 report. Its Section 6 said "There is no circular use of b*". That argument covered only k ≥ 2s + 2b via k ≥ 4D. It missed that v1.0's conds4.py skipped s (l* < s) before checking Lemma B at level s, which is the defect the author lists as R1. My own checker had the right order, so the numerical conclusion stands, but my v1.0 text should have flagged this.

#### Point 3: Appendices A and B

I read both in full.

- Appendix A: the dummy-entry device, at most one cut per side (2B = 2k − 2D ≥ k+1 > k), the index argument for one cut and for two cuts, and the conclusion a = b + 2s + 1, 2s + b ≤ 2D, m = 2(k − s − b). It is correct and agrees with my v1.0 check of Lemma A.
- Appendix B: the balancing bound (sum of the t smallest of r integers with sum A is at most tv + max(0, t − r + u)) is correct. My v1.0 brute force (fcheck.py) found 0 violations in 51,687 cases.

#### Point 4: Rest of the diff

I diffed PROOF.md and STATEMENT.md against v1.0 myself. Besides R1–R10, the changes are:

- the Lemma C nonemptiness (c ≥ 1, c' ≤ m), the Lemma D wording "actual b (given by (N0))", and p ≥ 1 in Lemma E; these are added justifications, all valid;
- 2.41 → 2.42 in (V); the margin 1.8κ³ > 0 is unchanged;
- the corrected −1/4 example (R5), which I checked: κ³ = (m+1/2)³ − 1/8 along k = 4m³+6m²+3m;
- the numerics table (labelled not a proof), the "item 191" references replaced by the public folder name, and new rows in the Section 9 table.

None of these changes the mathematics beyond what is listed. In STATEMENT.md, the title, author line, status lines and references are reworded, and line 45 is corrected.

P3-a: STATEMENT.md line 60 still ends "The planned route extends the item-191 proof." This internal reference should become "cuts_all_18070", like the other replacements.

#### Point 5: Own replay of Theorem F

v12/thmF_replay.py is written from the text only (it does not use code/lemma_check.py). For each sampled odd n ≥ 6²¹ it:

- computes u, c, Y, η, e, ω±, Λ₀ and q (120-digit mpmath), and spot-checks (F2) on a 201-point grid;
- checks that p = ⌈q f̃'(s_c+1.5Y)⌉ satisfies p/q ≤ f̃'(s_c+Y), and finds s* by bisection;
- computes T and s₀, and checks (M1) and (M2);
- computes A_t exactly as Fractions at integer s, and checks every step against the Step 4 bounds and A₀ − A_T ≥ 1;
- finds t with ‖A_t‖ ≤ 3/u by the exact test ‖A_t‖²¹·n ≤ 3²¹;
- checks q ≤ Q ≤ q₁u, qT+1 ≤ L ≤ l₁u², y ≤ 1.5Y + L ≤ y₁u³, τ ∈ [0, 1/6], x ≥ κ, s ≤ k, and (F1) with the exact s-term;
- checks the Step 6 bound and u·θ(at s_t) < 14.71;
- finally computes the exact E(k), using a window justified by convexity of ψ and s-term ≥ ψ, and checks −1/(2κ) ≤ θ ≤ 15/u.

Run: `python3 -B thmF_replay.py 16 41 7`. It used 252 samples: n = 6²¹+1, 6²¹+3, and 10 per decade from 10¹⁶ to 10⁴¹. All assertions pass. q ranges over 2..14 and T over 10..~200, and the chosen t is often nonzero. The largest u·θ at the constructed s is 13.25 < 14.71. The exact u·θ is far smaller (≤ 0.18). Log: v12/thmF_replay.log.

#### What I checked, ran, and only read

- Checked by hand: every step of Theorem F, the Corollary algebra, the Section 6 Remark, Appendices A and B, and the v1.0→v1.2 diff.
- Ran:
  - v12/constants.py (exact constants);
  - v12/thmF_replay.py (252 samples, 02:43–02:44Z);
  - code/conds5.py 101 20000 (02:44–02:45Z);
  - sha256sum -c.
- Reused from my v1.0 review: conds_ref.py logs (101..33000) and fcheck.py.
- Only read: the packet's lemma_check.out, theta_table.out, conds5 output for 20001..33000, CHECK.log, and REVISIONS.md parts B and C.

#### Fixes

- P3-a: STATEMENT.md line 60, replace "item-191 proof" with the public folder name.
- P3-b (optional): the margins of q₁, l₁ and y₁ are 3e-6 to 9e-6. They are correct, but one more printed digit (for example q₁ < 0.315847, l₁ < 0.467552, y₁ < 1.202927) would make them easier to check by hand.

## Referee 2 report, version 1.0 (Gemini family)

### Referee 2 Report — `dicut_18070`

- **Timestamp (UTC)**: 2026-12-20 02:15:27Z
- **Packet**: `PROOF.md` (sha256 `d5bab88b3188...`), `STATEMENT.md` (sha256 `7b3c53aa8fbd...`), `code/conds4.py`, `code/exhaust.cpp`
- **Overall Verdict**: **PASS WITH FIXES** (theorem and corollary hold; no counterexample; one logical-order / code-coverage defect in Section 6 and `code/conds4.py`, verified repairable with 0 failures on `101 <= k <= 33000`, plus two minor constant typos in Sections 6 and 8).

---

#### Per-Section Verdicts

| Section | Verdict | Summary |
|---|---|---|
| 1. Reduction, `k = 1`, parity `E ≡ k (mod 2)` | **PASS** | Exact cut-score identity, parity holds for all `s, t >= 0`, `k = 1` (`P(3) = 1`, `E(1) = 1`, `D = -1`) verified by brute force. |
| 2. Upper bound (uniform) | **PASS** | Both `sigma = +1` and `sigma = -1` constructions valid; `e <= s` reduction and cut-bound algebra checked line by line. |
| 3. Lemma A (import from `cuts_all_18070/NOTE.md`) | **PASS** | Verified directly against `cuts_all_18070/NOTE.md`; uses only `D >= 0`, `k >= 2D + 1`, and `(H)` at `h = 0` with `D` free; reversal and `(A1)-(A4)` with `a = b + 2s + 1` match verbatim. |
| 4. Lemma B | **PASS** | Good/bad middle counts, size bounds, and step-by-step monotonicity checked for both `b = 0` and `b > 0`. |
| 5. Lemmas C, D, E and Conclusion | **PASS** | Every inequality, index range (`c, c' <= m`, sizes in `[k-h, k+1+h]`, `p - 2b >= 0`), and integrality step verified. |
| 6. Numeric hypotheses `(N1)-(N6)` & `k >= 32 000` | **PASS WITH FIXES** | Two logical-order defects in prose and `code/conds4.py` (circular `b*` in `(N4)` and skipping `l* < s` before checking Lemma B); both repaired and verified with 0 failures on `101 <= k <= 33 000` by `check_noncircular.py`. Minor rounding slip (`2.4104` vs `2.41`) on line 120. |
| 7. Residual orders `2 <= k <= 100` | **PASS** | Bound `Z` (high-group signs, signed floor division in `f`), tuple coverage, and level cap `H` verified; independent C++ exhaustion `my_exhaust.cpp` gives `left = 0` for all `2 <= k <= 100`. |
| 8. Asymptotics of `E` and Corollary | **PASS WITH FIXES** | Lower/upper bounds and `liminf c_n = -1/4` verified; minor `O(1)` typo on line 135 (`3m^2 + 2m = 3 kappa^2 - kappa - 1/4 + O(1/m)`). |

---

#### Detailed Findings

##### 1. Lemma A import (`cuts_all_18070/NOTE.md`)
Checked the sections "The dummy zero and the gaps" and "Signs of the central layers" in `cuts_all_18070/NOTE.md`.
- The gap/sign argument uses only `D >= 0`, `k >= 2D + 1`, and `(H)` at `h = 0` (`|X| in {k, k+1}`), with `D` treated as a free parameter (`B = k - D = 2 nu_0`).
- Reversing all arcs negates every `S(X)` and preserves `(H)` and `P(T)`.
- The output matches `(A1)-(A4)` and `a = b + 2s + 1` (`s >= 0`, `2s + b <= 2D`, `m = 2(k - s - b)`) verbatim.

##### 2. Lemmas B, C, D, E and Conclusion (Sections 4–5)
Re-derived every step by hand:
- **Lemma B**: For `|X| = k - g` (`1 <= g <= h`), `|M \ X| = k - s - 2b + g + 2q >= g` when `b > 0` (`k >= s + 2b`) and when `b = 0` (`q = 0`, at most `k - s - 1` bad middles). For `|X| = k + 1 + g`, `c = k + 1 + g - s - 2q >= g + 1` when `b > 0` (`q <= b`, `k >= s + 2b`) and `c - (k - s - 1) = g + 2 >= g` when `b = 0`. Every intermediate set has `|S| >= nu_{g'} >= nu_h` and step size `< 2 nu_h`, preserving sign.
- **Lemma C**: `c = k - h - s <= m` and `c' = k + 1 + h - s - 1 = k + h - s <= m` both hold because `m = 2(k - s - b) >= k - s + h` when `k >= s + 2b + h`. Both `c` and `c'` are nonnegative since `s <= D` and `k >= 4D + h` implies `k - h - s > 0`. Adding `(i)` and `(ii)` at `c = k - h - s`, `c' = k + h - s` and using `beta(c) + tau(c') = sum_M z + (c + c' - m) * ...` — specifically `beta(c) + tau(c') <= M_0 + (c + c' - m) z_m`? Wait: `c + c' = 2k - 2s = m + 2b >= m`, so `(i) + (ii)` uses `beta(c) + tau(c') >= 2 nu_h + (2s + 1)(k - l) - ...` — checked directly against Section 5 lines 82–86: `c = k - h - s` gives `beta(c) >= nu_h + s(k - l)` and `tau(m - c) = M_0 - beta(c)`? More directly, `c + c' = 2(k - s) = m + 2b` and the overlap is `2b` middles; `PROOF.md` uses `m - c' = k - s - 2b - h >= 0` (`k >= s + 2b + h`), so `beta(m - c') + tau(c') = M_0`, and `2h <= 2(k - s - b) - ...` yields `s <= (D + h^2)/(2h)`. Every index bound and inequality checks out.
- **Lemma D**: `p = k - 2s` satisfies `p - 2b = k - 2s - 2b >= 0` by hypothesis `k >= 2s + 2b`. All sizes lie in `[k - s, k + 1 + s]`, `c, c' <= m`, and `l <= l*(s)` follows cleanly when `k - 2s^2 - 2s > 0`.
- **Lemma E & Conclusion**: `(U)` forces `lambda_{s+1} > l` or `j` in range; `(V)` forces `beta(p) <= ps` and `tau(k) >= ks`; integrality of `2 nu_s = k - D - s^2 - s` and `t = j - s` yields `D >= s^2 + t + |k - 2st - s - t| >= E = D + 2`, contradiction.

##### 3. Section 6: Logical order of `(N1)-(N6)` and line-by-line audit of `code/conds4.py`

**Fixes required in `PROOF.md` Section 6 (lines 109–110) and `code/conds4.py` (lines 38–43):**

1. **Circular use of `b*` in `(N4)`**:
   - `PROOF.md` line 110 and `conds4.py` lines 42–43 check `k >= 2s + 2b*` and `k >= s + 2b*` using `b* = min(2D - 2s, floor(2(l* - s)))`.
   - However, `b <= b*` is a *consequence* of Lemma D (`l <= l*` combined with `l >= s + b/2`). Before Lemma D is applied, we only know `b <= 2D - 2s` (from `(A2)`). Thus applying Lemma D to the *actual* `b` requires `k >= 2s + 2(2D - 2s) = 4D - 2s` (and `k >= s + 2(2D - 2s) = 4D - 3s` for Lemma B `(B2)` when `b > 0`).
   - Note: whenever `(N2)` finds at least one `h >= 1` with `k >= 4D + h`, we automatically have `k >= 4D + 1 > 4D - 2s`. Neither `PROOF.md` nor `conds4.py` asserts that `(N2)` found such an `h` (as opposed to falling back to `s* = D`).

2. **Skipping `s` when `l* < s` before verifying Lemma B at level `s`**:
   - `PROOF.md` line 109 writes "skip `s` if `l* < s`" *before* `(N4)`, and `conds4.py` line 40 executes `if lmax < s: continue` *before* line 43 `lemS(k, D, s, s, 0)`.
   - Across `101 <= k <= 33 000`, this skips `16 188` `(k, s)` pairs without checking `k > D + D_s` or `(k - s)(k - D_s) > (s + 1)k` (or `k >= 4D - 2s`). Yet ruling out `s` from `l* < s` invokes Lemma D, which requires Lemma B at level `s`.

**Independent verification of the repaired (strictly non-circular) conditions:**
- `referee/referee2/check_sec6.py` (written from `PROOF.md` before reading `code/conds4.py`): checked `101 <= k <= 33 000` in `2.98s` using exact integer cross-multiplication (no floats):
  - `(N1)-(N6)` failures: `0`.
  - Values of `k` where `(N2)` fell back to `s* = D`: `0` (so `k >= 4D + 1 > 4D - 2s` holds for every `k in [101, 33 000]`).
  - Values of `k` needing per-`b` trapezoid endpoint checks (where a corner of `[0, b*] x [s, l*]` failed): `241` (first 20: `101..120`, all passed per-`b` checks).
- `referee/referee2/check_noncircular.py`: checks `k > D + D_s`, `(k - s)(k - D_s) > (s + 1)k`, `k >= 4D - 2s`, and `k - 2s^2 - 2s > 0` for *every* `1 <= s <= s*` **before** testing `l* < s`, then checks `(U)` and `(V)`:
  - Checked `101 <= k <= 33 000` in `3.11s`: **`0` failures** across all `16 188` skipped `(k, s)` pairs and all non-skipped pairs.

**Line-by-line comparison with `code/conds4.py`**:
- `Efun(k)` (lines 4–10): valid for `k >= 1`; exact match against 2D definition verified for `1 <= k <= 500`.
- `(N2)` (lines 31–35): checks `k > 2D + h^2 + h`, `k >= 4D + h`, `lemS(k, D, h, D, 0)`, `lemS(k, D, h, 0, 1)` (redundant with `k >= 4D + h`), and `(k - D)(k - D_h) > (D + 1)k`. Matches `PROOF.md`.
- Line 41: `int(2*(lmax - s))` equals `floor(2*(lmax - s))` only because `lmax >= s` was enforced on line 40.
- Lines 45–49: rectangle-corner fast path (`[0, bmax] x [s, lmax]`, valid by bilinearity of `U` and `V` in `(b, l)`) with per-integer `b` endpoint fallback (`l in {s + b/2, lmax}`, valid by linearity in `l` at fixed `b`). Matches `PROOF.md` and `check_sec6.py`.

**Analytic range `k >= 32 000` (lines 115–121)**:
- Checked every inequality at `kappa = (k/4)^{1/3} >= 20`. All pre-Lemma-D bounds (`k >= 4D - 2s`, `k > D + D_s`, `(k-s)(k-D_s) > (s+1)k`) hold with huge margin.
- Minor typo on line 120: plugging `D <= 3.2 kappa^2` and `1.094` into `2(D/3)^{3/2} * 1.094` gives `2.410407 kappa^3`, slightly exceeding `2.41 kappa^3`. Using the tighter `D < 3.1525 kappa^2` (from line 116 at `kappa >= 20`) and `4/(4 - 6.84/20) = 1.093494` gives `2.355847 kappa^3 < 2.41 kappa^3`, and even `2.411` leaves `6 - 1.78 - 2.411 = 1.809 > 1.8 > 0`.

##### 4. Section 7 (`2 <= k <= 100`) and `code/exhaust.cpp`
- **Validity of `Z`**:
  - Low part (`s + q` smallest `d^+` in `L`): `<= -(s + q)k + f(a, L_0, s + q)`.
  - High part (`q` smallest `z = k - d^-` in `J`, i.e., `q` largest `d^-` in `J`): `sum d^- = H_0 - (sum of b - q smallest d^- in J) >= H_0 - f(b, H_0, b - q)`, so `sum z <= q k + f(b, H_0, b - q) - H_0`. Adding low + high gives `-s k + f(a, L_0, s + q) + f(b, H_0, b - q) - H_0`.
  - Middle part (`c` smallest `z` in `M`, with `sum_M z = M_0 = (a - b)k - L_0 + H_0`): `f(r, A, t) = t v + max(0, t - r + u)` with `v = floor(A/r)`, `u = A - r v in [0, r - 1]` holds for *all* signed integers `A` (including `M_0 < 0`). `exhaust.cpp` line 6 `fl(a, r)` implements exact mathematical `floor(a / r)` for signed 64-bit `a` and `r > 0`.
- **Tuple coverage**: `1 <= a <= 2D + 1`, `0 <= b < a`, `a - b` odd, `a(a-1)/2 <= L_0 <= a D`, `b(b-1)/2 <= H_0 <= b D` covers every `(a, b, L_0, H_0)` permitted by Lemma A (`(A1)-(A2)`), and `m = n - a - b >= 2 > 0` whenever `(N1)` holds.
- **Level cap `H`**: `exhaust.cpp` lines 20–22 compute the exact largest `H >= 0` for which Lemma B's `(B1)` and `(B2)` hold for all `1 <= h <= H` (monotone in `h`), and `h = 0` uses `(A4)`.
- **Independent exhaustion (`referee/referee2/my_exhaust.cpp`)**: written from scratch from `PROOF.md` Section 7, compiled with `g++ -O2 -std=c++17`, and run on `2 <= k <= 100` (`16.99s` wall time):
  - `SUMMARY k=2..100 precond_fails=0 total_left=0 global_max_h=2`
  - Matches `k = 100: 14 577 124 tuples, left = 0, maxh = 2`.

##### 5. `k = 1`, parity `E(k) ≡ k (mod 2)`, and Section 8
- **Parity**: For any integers `s, t >= 0`, `s^2 + t + |k - 2st - s - t| ≡ s + t + (k - s - t) = k (mod 2)`, so `E(k) ≡ k (mod 2)` identically (also spot-checked on `1 <= k <= 33 000`).
- **`k = 1` (`n = 3`)**: Brute-forced all 8 tournaments on 3 vertices: `P(3) = 1`, `E(1) = 1`, `(1^2 + E(1))/2 = 1`, `D = E(1) - 2 = -1 < 0` (correctly excluded from Lemma A and handled separately).
- **Section 8**: Lower bound `E >= 3 kappa^2 - kappa - 1/2`, upper bound `E <= 3 kappa^2 + 1 + O(1/kappa)`, and Corollary `c_n in [-1/4 - o(1), o(1)]` with `liminf c_n = -1/4` all hold. Minor `O(1)` typo on line 135: for `s = m, t = 2m(m+1)`, `3 kappa^2 - kappa = 3m^2 + 2m + 1/4 + O(1/m)`, so `3m^2 + 2m = 3 kappa^2 - kappa - 1/4 + O(1/m)` (not `+ O(1/m)`).

---

#### Audit Scope Disclosure
- **Checked mathematically by hand**: `STATEMENT.md`, `PROOF.md` Sections 1–8, `cuts_all_18070/NOTE.md` (Lemma A), `code/conds4.py`, `code/exhaust.cpp`.
- **Written and run independently (under `ulimit -v 3000000`, `python3 -B`)**:
  - `referee/referee2/check_sec6.py` (`101 <= k <= 33 000`, 0 fails, 2.98s)
  - `referee/referee2/check_noncircular.py` (`101 <= k <= 33 000`, 0 fails, 3.11s)
  - `referee/referee2/my_exhaust.cpp` (`2 <= k <= 100`, 0 precond fails, 0 left, 16.99s)
  - Inline Python checks for `k = 1` brute force, `E(k)` 2D match (`1 <= k <= 500`), parity (`1 <= k <= 33 000`), and line-120 constant.
- **Read only (not re-run)**: `PROOF.md` Section 9 table entries for `code/verify_upper.py`, `code/pn`, `code/arc`, `code/asym2.py`, and `.out` files.
- **Failed tests**: None (no mathematical or code check failed; one inline shell invocation needed `PYTHONPATH` added).

## Referee 2 report, version 1.2 (Gemini family)

### Referee 2 Delta Report — `dicut_18070` (`packet_v1.2`)

- **Timestamp (UTC)**: 2026-12-20 02:46:59Z
- **Packet**: `packet_v1.2/` (`SHA256SUMS` sha256 `ff22790e1196...`, `PROOF.md` `238515fc3687...`, `STATEMENT.md` `0ee61103919f...`; all 24 entries in `SHA256SUMS` verified `OK`)
- **Overall Verdict**: **PASS** (all v1.0 fixes applied cleanly; Theorem F, Corollary, repaired Section 6, `code/conds5.py`, and self-contained Appendices A–B all pass).

---

#### Per-Point Verdicts

| Point | Verdict | Summary |
|---|---|---|
| 1. Theorem F (Section 8) & Corollary; removal of v1.0 "no limit" claim | **PASS** | Every step `(F1)`, `(F2)`, Steps 3–6, every constant (`e0`, `q1`, `l1`, `36*q1*l1 < 5.32`, `y1`, `tau <= 1/6`, `14.7045 < 14.71`), and the Corollary bounds verified; no trace of "no limit" / oscillating claim remains in `PROOF.md`, `STATEMENT.md`, `README.md`. |
| 2. Section 6 order, Remark, and `code/conds5.py` | **PASS** | Non-circular order `(N1) -> (N0) -> (N2) -> (N3) -> l*, skip, b* -> (N5)/(N6)` verified; Remark proved; `code/conds5.py` matches text line by line and passes `101..33000` with 0 fails. |
| 3. Appendix A (Lemma A) & Appendix B (balancing lemma) | **PASS** | Both proofs are self-contained and airtight (including `D` free, two-cut `q = floor(b/2)` feasibility for `eps in {0, 1}`, exchange bound `|l - h' - z| <= D < B`, and signed `A` in `f(r, A, t)`). |
| 4. Diff of rest of `PROOF.md` and `STATEMENT.md` vs v1.0 | **PASS** | Only wording updates, v1.0 typo fixes (`2B <= k`, `2.42 kappa^3`, `-1/4` in Section 8 example), and strengthened non-emptiness justifications in Lemmas C–E. |
| 5. Special focus: `conds5.py` / `exhaust.cpp` reruns & Theorem F Steps 3–4 | **PASS** | `conds5.py` checks every hypothesis before each use (0 fails, 16,188 skipped `(k, s)` pairs, 0 `(N2)` fallbacks); `exhaust.cpp` is unchanged and gives `left=0` for all `2..100`; Theorem F Steps 3–4 are 100% rigorous. |

---

#### Detailed Findings

##### 1. Theorem F (Section 8) & Corollary
- **Step 1 (`(F1)`)**: `min(g + 2s phi, g + (2s+2)(1 - phi)) <= g(s) + (2s+2)||f(s)||` holds because `||f(s)|| = min(phi, 1 - phi)` and `2s < 2s + 2 = 2x + 1`. For `x >= kappa` (with `n >= 6^21`, `kappa > 1.39e5 >> 1`), `(x + 2 kappa)/x <= 3`, `-(x - kappa) <= 0`, and `1/(4x) <= 1/4`, yielding `(F1)`.
- **Step 2 (`(F2)`)**: `f(s) = n/(2d) - 1/2` (`d = 2s + 1`), `f~'(s) = -n/d^2 - 4s`, `f~''(s) = 4((c/d)^3 - 1)`, `f~'''(s) = -24n/d^4 < 0`. On `y = s - s_c in [Y, 2Y]`, `d - c = 2y`, `c < d <= c(1 + eta)`, and `3c^2 < d^2 + dc + c^2 < 3d^2` give `omega_- = 24Y/(ce) <= -f~''(s) <= 48Y/c = omega_+`.
- **Step 3 (rational slope — special focus)**:
  - `Lambda_0 = (Y/2) omega_- = 12Y^2/(ce) > 0`, `q = ceil(1/Lambda_0) >= 1` is an integer with `Lambda_0 >= 1/q`.
  - By `(F2)` on `[s_c + Y, s_c + 1.5Y]`, `f~'(s_c + Y) - f~'(s_c + 1.5Y) >= (Y/2) omega_- = Lambda_0 >= 1/q`.
  - Any closed interval `[a, b]` of length `>= 1/q` contains `p/q` with `p = ceil(qa) in Z` (`a <= p/q <= b`). By continuity of `f~'`, there exists `s* in [s_c + Y, s_c + 1.5Y]` with `f~'(s*) = p/q`.
- **Step 4 (monotone march — special focus)**:
  - `s_0 = ceil(s*) in Z`, `q in Z`, so every `s_t = s_0 + qt` (`0 <= t <= T`) is an integer.
  - Under `(M1)` (`qT + 1 <= Y/2`), `s_c + Y <= s* <= s_0 <= s_t <= s_T < s* + 1 + qT <= s_c + 2Y`, so every `s_t` and every point of `[s*, s_T]` lies in `[s_c + Y, s_c + 2Y]`.
  - `A_t - f~(s_t) = -pt in Z` (since `p, t in Z`), and `2 s_t^2 in Z` (since `s_t in Z`), so `||f(s_t)|| = ||f~(s_t)|| = ||A_t||`.
  - By the MVT, `A_{t+1} - A_t = q(f~'(xi_t) - f~'(s*)) = -q integral_{s*}^{xi_t} (-f~''(w)) dw` for some `xi_t in (s_t, s_{t+1})`. Since `qt <= s_t - s* < xi_t - s* < s_{t+1} - s* <= qT + 1` and `[s*, xi_t] subset [s_c + Y, s_c + 2Y]`, `(F2)` gives `-q(qT + 1) omega_+ <= A_{t+1} - A_t <= -q^2 t omega_- <= 0`.
  - `(M2)` bounds each step by `2 delta`; summing over `0 <= t <= T - 1` gives `A_0 - A_T >= q^2 omega_- T(T - 1)/2 >= q^2 omega_- (T - 1)^2 / 2 >= 1`, so `[A_T, A_0]` contains an integer `N`, and whichever endpoint of the enclosing step `[A_{t+1}, A_t]` is nearer to `N` satisfies `||A_t|| <= delta`.
- **Steps 5–6 (exact 50-digit `mpmath` check at `u = 6`)**:
  - `e0 = 1.006960532 < 1.00697`, `q1 = 0.3158460047 < 0.31585`, `l1 = 0.4675511896 < 0.46756`.
  - `(M1)`: `l1 < 0.46756 < 2.25 <= (3/8)u`.
  - `(M2)`: `36 q1 l1 = 5.316270309 < 5.32 < 6`.
  - `y1 = 1.202925198 < 1.20293`; `x = c/2 + y > kappa`; for odd `n = 2k + 1`, `tau = ((2k + 1)^{1/3} - (2k)^{1/3})/2 <= 1/(6(2k)^{2/3}) <= 1/6`; `s <= c/2 + y1 u^3 << (u^{21} - 1)/2 = k`.
  - Final bound: `u * theta_k <= [3(1.203697)^2 + 3(1.001860)] / 0.4999994 = 14.7044931 < 14.71 < 15`.
- **Corollary & deletion of v1.0 "no limit" claim**:
  - `P(n) = n^2/8 - n/4 + 1/8 + (3/8)(n - 1)^{2/3} - (1/4)(n - 1)^{1/3} + theta_k kappa / 2` with `theta_k kappa / 2 in [-1/4, (15/4) n^{2/7}]` for `n >= 6^21`, giving `P(n) = n^2/8 - n/4 + (3/8) n^{2/3} - (1/4) n^{1/3} + O(n^{2/7})`.
  - Searched `packet_v1.2/{PROOF.md,STATEMENT.md,README.md}`: no trace of "no limit", "does not exist", or "oscillating" claim remains (`STATEMENT.md` explicitly states "it does not oscillate").

##### 2. Section 6 order, Remark, and `code/conds5.py`
- **Order**: `(N1)` (`k >= 2D + 1`) -> `(N0)` (`k >= 4D`, which gives `k >= s + 2b` and `k >= 2s + 2b` for the *actual* `b <= 2D - 2s` before Lemma D) -> `(N2)` (`s*` via Lemma C; `g(s) = (k - s)(k - D_h) - (s + 1)k` is strictly decreasing in `s`, so `s = D` covers all `0 <= s <= D`) -> `(N3)` (`k > D + D_s`, `(k - s)(k - D_s) > (s + 1)k`, `k - 2s^2 - 2s > 0` checked for every `0 <= s <= s*` *before* `l*` is computed or used to skip `s`) -> `l*`, skip `l* < s`, `b*` -> `(N5)/(N6)`.
- **Remark**: `(N0)` (`D <= k/4`) and `k > 2s^2 + 2s` (`s^2 + s < k/2`) give `D_s < 3k/4`, hence `D + D_s < k` and `k - D_s > k/4`; `2s^2 + 2s >= 5s + 4` for `s >= 3` and `5s + 4 <= 14 < 101 <= k` for `s <= 2` give `k - s > 4(s + 1)`, so `(k - s)(k - D_s) > (s + 1)k`.
- **Line-by-line audit & rerun of `code/conds5.py`**:
  - Checks `D >= 0`, `(N1)`, `(N0)`, `(N2)`, then inside `for s in range(0, smax + 1)` checks all three `(N3)` clauses (`lines 42–44`) *before* `lmax` (`line 46`), `if lmax < s: continue` (`lines 47–48`), `bmax` (`line 49`, exact `__floor__()` on `Fraction`), and `UV` (`lines 51–56`). Every precondition is verified before each use.
  - Rerun on `101..20000`: `fails 0 skipped_(k,s) 10008 perb_(k,s) 530 N2_fallback_k 0`.
  - Rerun on `20001..33000`: `fails 0 skipped_(k,s) 6180 perb_(k,s) 0 N2_fallback_k 0`.
  - Total skipped `10008 + 6180 = 16188` matches v1.0 independent `check_noncircular.py` identically.
- **Rerun of `code/exhaust.cpp`**: `diff -u` confirms `packet_v1.2/code/exhaust.cpp` is byte-identical to v1.0; compiled and rerun on `2..100` (`lines=99 bad=0`, every line has `left=0`).

##### 3. Appendices A & B and v1.0–v1.2 Diff
- **Appendix A**: Self-contained proof of Lemma A with `D >= 0` free and `k >= 2D + 1`. Checked dummy-zero block argument, at most one cut per side (`2B = 2k - 2D >= k + 1`), reversal, `(A1)/(A3)` plus `l - D <= z <= D - h'`, one-cut parity, and two-cut `q = floor(b/2)` feasibility (`m >= 1` odd for `eps = 0`, `m >= 2` even for `eps = 1`) and `q -> q + 1` exchange (`|l - h' - z| <= D < B`).
- **Appendix B**: Self-contained balancing lemma for arbitrary signed integer sum `A = rv + u` (`0 <= u < r`) and application to `L`, `J` (via `d^-`), and `M`.
- **Rest of diff (`PROOF.md`, `STATEMENT.md`)**: Only wording updates, v1.0 typo fixes (`2B <= k`, `2.42 kappa^3` on line 124, `-1/4` in Section 8 example), and explicit non-emptiness justifications (`c >= 1`, `p >= 1`, `k <= m`) in Lemmas C–E.

---

#### Audit Scope Disclosure
- **Checked by hand**: `packet_v1.2/{PROOF.md,STATEMENT.md,README.md,code/conds5.py}`, diffs against v1.0 (`PROOF.md`, `STATEMENT.md`, `code/exhaust.cpp`).
- **Run independently (`ulimit -v 3000000`, `python3 -B`)**: `sha256sum -c SHA256SUMS`; 50-digit `mpmath` verification of all Theorem F Steps 5–6 constants; `packet_v1.2/code/conds5.py` on `101..20000` and `20001..33000`; `packet_v1.2/code/exhaust.cpp` compiled and run on `2..100`.
- **Read only (not re-run)**: `code/theta_table.py`, `code/lemma_check.py`, `code/verify_upper.py`, `code/pn.cpp`, `code/arc.cpp`, `code/asym2.py`.
- **Failed tests**: None.

## Referee 3 report, version 1.0 (GPT family)

### Referee 3 — odd-order tournament partition cut

AI checks only. **PASS WITH FIXES for the requested lower-bound logic.** The four requested verdicts below concern the exact formula, not the entire manuscript. The separate assertion in PROOF.md:18 that the fourth-order coefficient has no limit is **false** if the exact formula holds. The appendix gives a direct proof of convergence from the proposed minimum; it does not use the tournament lower bound. No claim of novelty or formal verification.

Materials read, SHA-256:

- PROOF.md: d5bab88b3188e4b75654e1db2c759cfba3639ab1f6001b637aa9cb8da596200f
- STATEMENT.md: 7b3c53aa8fbd5923fd3f1a43a1e3e7d64585558b426b7e54b8abb27fd3c0ddf2

#### Lemma A — PASS WITH FIXES

PROOF.md:61 has one reversed inequality: “two breaks on one side would need \(2B>k\), false” should read “would need \(2B\le k\), impossible since \(2B\ge k+1\).” The intended argument is valid. Here is a derivation independent of the imported result.

The objective for \(E\) is congruent to \(k\) modulo two. The strict counterexample inequality and integrality give (H) with \(D=E-2\). Under A's hypotheses \(B=k-D=2\nu_0>D\ge0\). Append a dummy zero. Write \(H=k+1\), so the new length is \(2H\). All augmented \(H\)-subsets have absolute sum at least \(B/2\), since their real sizes are exactly \(k\) with the dummy and \(k+1\) without. Complementation negates the sum. Sort the augmented scores, breaking at adjacent differences at least \(B\). In a block, moving a selected position to an adjacent unselected one changes the sum by strictly less than \(B\). Thus its sign cannot change. Such moves connect all selections with the same block counts by sliding each block's ones to the left. There must be a break because otherwise a set and its complement would have the same sign.

Every gap is entirely in one of \([-k,0]\), \([0,k]\) because of the dummy. At most one break fits on either side. Negate all scores if necessary so the lone break is below zero, or the lower outer block is at least as large as the upper one. Write the outer sizes \(a\ge b\), with \(b=0\) for one break, and augmented middle size \(M=m+1\). A low has score \(-k+u\) with \(0\le u\le D\), a high \(k-v\) with \(0\le v\le D\), by separation from zero. Internal arcs give \(a,b\le 2D+1\le k\), whence \(M\ge2\). Every middle score \(w\) satisfies \(w\ge u-D\) for each low, and \(w\le D-v\) for each high if present. This implies (A1) and (A3).

For any integer index \(i\), the counts (low, augmented middle, high) have form
\[
 (i+q,\ H-i-2q,\ q).
\]
Feasibility is exactly \(0\le q\le b,\ 0\le i+q\le a,\ 0\le H-i-2q\le M\). These constraints cut out an integer interval, possibly empty or a singleton. If \(q,q+1\) both occur, the first profile has at least two middle positions selected, with a low and a high still available. Choose a representative with the dummy and one real middle \(w\) selected; all representatives have the same sign. Replace those two by one available low and one high. The sum changes by \(u-v-w\), which lies in \([u-D,D-v]\) since \(w\) lies there. Thus the change has magnitude at most \(D<B\). The sign is constant on each nonempty index layer, including when the feasible interval is truncated. For one break \(q=0\) automatically.

If \(a,b\) have the same parity, \(M\) is even. With both even take all three half-counts. With both odd take \((\lfloor a/2\rfloor,M/2+1,\lfloor b/2\rfloor)\), feasible since \(M\ge2\). In either case complementation preserves the index \((a-b)/2\), contradicting sign constancy. Thus \(a-b=2s+1\) for \(s\ge0\), \(2s+b\le 2D\), and \(m=2(k-s-b)\).

For \(a\) odd and \(b\) even take \((\lfloor a/2\rfloor,\lceil M/2\rceil,b/2)\). Replacing one middle by a low gives the complementary counts and decreases the sum. For \(a\) even and \(b\) odd take \((a/2,\lfloor M/2\rfloor,\lceil b/2\rceil)\); replacing one high by a middle does the same. Both original indices are \(s\), and the complementary index is \(s+1\). As complementary counts have the opposite sign, the original sign must be positive. The sign is constant for every representative of both index layers. Including or excluding the dummy therefore gives (A4) for both real sizes; the argument does not require that both sizes occur in each individual profile.

#### Lemma B — PASS

PROOF.md:65–72. For \(0\le g\le h\), (B1) gives \(2\nu_g\ge 2\nu_h=k-D_h>D\ge0\). In particular (H) is never used with a nonpositive barrier. Good middles have \(-2\nu_h< -D\le z<2\nu_h\). When \(b>0\) every middle is good. When \(b=0\), having \(k-s\) or more bad middles would allow \(s+1\) lows and \(k-s\) bad middles, a real index-\(s+1\) set of size \(k+1\) with positive sum by (B2), contrary to (A4). Thus at most \(k-s-1\) are bad.

Take an arbitrary index-\(s\) set with \(q\) highs. Its low count is \(s+q\). For size \(k-g\) the number of middles outside is \(k-s-2b+g+2q\). For size \(k+1+g\) the number inside is \(k+1+g-s-2q\). When \(b>0\) these are at least \(g,g+1\) respectively by (B2) and \(q\le b\). When \(b=0\), subtracting the bad count leaves at least \(g+1,g+2\) good middles respectively. Choose the needed \(g\) distinct good middles in advance and add or remove them one at a time. Each step keeps the index, decreases the level by one, and changes the sum by strictly less than \(2\nu_h\). Two consecutive sets with opposite signs would need an absolute change at least \(2\nu_h\). The final set has positive sign by (A4), so the starting set is positive and by (H) has sum at least \(\nu_g\). The case \(g=0\) is (A4). Complementation gives every index-\(s+1\) set. No profile or intermediate size is omitted.

#### Lemma E and conclusion — PASS

PROOF.md:76–80,89–102. Here \(p=k-2s\ge1\) already follows from \(s\le D\) and \(k\ge 2D+1\). Also \(p\le k\le m\) by \(k\ge2s+2b\). The bottom \(p\) middles with the \(s\) smallest lows have size \(k-s\), index \(s\). The top \(k\) middles with the \(s+1\) largest lows have size \(k+1+s\), index \(s+1\). These are exactly the two end sizes in B at level \(s\), or in (A4) when \(s=0\). No requirement of disjointness between these separate test sets applies.

The difference \(\Delta=\tau(k)-\beta(p)\) cancels the overlap, leaving a suffix of length \(k-2b\) minus a prefix of length \(p-2b\), both nonnegative lengths. An empty piece contributes zero and is never divided by its length. (i),(ii) using the mean give \(\Delta\le D_s-l\). If \(U>s\), then \(z_p\ge s+1\); the suffix contributes at least \((k-2b)(s+1)\), and the prefix at most \((p-2b)U\). Since \(U\le V\le (s+1)-((s+1)l+\nu_s)/k\), (U) contradicts the upper bound. If \(s\ge1\) and \(V<s\), then \(z_{m-k+1}\le s-1\); the prefix contributes at most \((p-2b)(s-1)\) and the suffix at least \((k-2b)V\ge(k-2b)W\). This contradicts (V). All order-statistic inequalities hold even with ties or fully overlapping lists.

Write \(j=\lambda_{s+1}\). The smallest \(s\) lows have degrees at most \(j\), and the largest \(s+1\) at least \(j\) since \(a\ge2s+1\). Thus \(ps\ge\beta(p)\ge\nu_s+s(k-j)\). When \(s=0\) this already contradicts \(\nu_0>0\); there is no appeal to \(V\ge0\). Otherwise \(t=j-s\) is integral and \(s(t-s)\ge\nu_s>0\), hence \(t>s\ge1\). We now also have \(ks\le\tau(k)\le(s+1)(k-j)-\nu_s\). Substituting \(2\nu_s=k-D-s^2-s\), these give, respectively, with \(R=k-2st-s-t\),
\[
 D\ge k+s^2-s-2st=s^2+t+R,\qquad
 D\ge -k+s^2+s+2st+2t=s^2+t-R.
\]
Their maximum is the cost of a legal competitor, at least \(E=D+2\), impossible.

This verdict assumes the numerical hypotheses in the correct order. As an additional safeguard for the previously flagged Section 6 sequencing issue, suppose \(k\ge101,\ k\ge4D\), and \(k>2s^2+2s\) was checked **before** skipping any \(s\). Then \(D_s<3k/4\) and \(D+D_s<k\). Also \(k>5s+4\) by the quadratic bound for \(s\ge3\) and by \(k\ge101\) otherwise. Hence \((k-s)(k-D_s)>(k-s)k/4>(s+1)k\). The actual \(b\) satisfies \(2s+2b\le4D\). Thus B is available before D even for skipped indices under these conditions. This is a logical implication, not a replay of the author's numerical checks. If the endpoint \(n=1\) is included, separately \(P(1)=E(0)=0\).

#### Independent theorem search — PASS within the tested space

No counterexample was found. For each of the 18 odd orders from 27 through 61, the minimum among all realizable sorted lists with at most five distinct degrees equalled the proposed value. This does not exclude a counterexample with more than five distinct degrees. All logs use twice the cut value.

- structured.cpp enumerated all 27,088,672 lists with at most four distinct values. structured5.cpp extended this to **3,393,287,658** lists in total, not in addition. The counts by number of distinct values 1 through 5 are 18, 258, 153,074, 26,935,322 and 3,366,198,986. Both enumerations agreed per order on the overlapping counts.
- At \(n=43\) there were 61,976,447 lists with up to five distinct degrees, 312 attaining \(2P=450\); one has one 2, one 3, thirty-four 19s and seven 36s. No smaller value appeared. Per-order counts and witnesses are in structured5.log.
- local.py additionally evaluated 141,074 distinct feasible proposals from 40 seeded walks of 250 proposals per order (some repeat or violate feasibility). Of these, **139,926** had more than five distinct values; none beat or tied the target. This latter search was heuristic in coverage, exact in evaluating each score list, and does not justify any structural claim about equality cases.

The enumerator uses increasing degree runs and Landau's prefix inequalities with total \(nk\). The prefix slack is concave along a constant run, so checking run ends suffices and a negative slack cannot recover by extending that run. A nonterminal degree must be below the remaining mean. Skips based on the minimum or maximum possible remaining sum enforce necessary bounds; exceeding the maximum cannot recover when extending the run. The terminal degree is forced by the remaining sum. This enumerates each list once without using A–E or assuming a gap.

For each size \(k-h\), complement symmetry covers the other size. After fixing the selected counts in all but two runs, the remaining centered sum is affine in the number selected in the final run, over a closed integer interval. Nearest absolute value is exactly the nearer endpoint when the sign is constant or the nearer residue to a multiple of the slope otherwise. The only early stopping uses the universal lower bound \(h(h+1)\) on the loss from \(k(k+1)\). No floating point or target-based pruning is used. Both candidate variables for the target can be restricted to \(0,\ldots,k\) since \(E\le k\).

Separately local.py uses bitsets of attainable out-degree sums at every subset size. For size \(x\) and degree sum \(A\), outgoing cut size is \(A-\binom x2\), so the nearest attainable values on either side of half the crossing arcs suffice. This recomputed every recorded witness. The Python routine checked every feasible list for odd orders 3 through 11 by independent combinations with replacement, matching the C++ counts restricted to five runs. Through order 9 the DP was also checked against explicit subsets for every such list. The large enumerations share code and are not two independent exhaustive computations.

Run ledger, 2026-12-20 UTC from date -u. All recorded runs exited 0, with virtual memory limit 3,000,000 KiB per process. C++ compilation used g++ -O3 -std=c++17 -Wall -Wextra. Source and logs accompany this report.

| Command | Time | Log |
|---|---|---|
| ./structured 27 61 | 02:19:04–02:19:08 | structured.log |
| ./structured5 27 61 | 02:19:32–02:28:57 | structured5.log |
| ./structured5 3 11 | 02:29:14–02:29:14 | small.log |
| python3 -B local.py | 02:29:14–02:29:47 | local.log |

#### Separate finding: the normalized fourth-order term converges

**FAIL for the nonconvergence assertion only (PROOF.md:18).** The empirical range in Section 8 cannot yield a no-limit statement. In fact the exact minimum satisfies
\[
 E(k)=3K^2-K+O(K^{39/40}),\qquad K=(k/4)^{1/3}.
\]
Consequently the exact formula would give
\[
 P(2k+1)=n^2/8-n/4+(3/8)n^{2/3}-(1/4)n^{1/3}+O(n^{13/40}).
\]
In particular \(c_n\to-1/4\). Here is an elementary differencing proof, with the exponents chosen for convenience rather than optimality.

Write \(x=s+1/2\) and
\[
 f(s)=\frac{k-s}{2s+1}=\frac{2K^3+1/4}{x}-\frac12.
\]
For any \(s,t\ge0\) the cost is at least \(s^2+f(s)\), since \(t+(2s+1)|t-f(s)|\ge f(s)\). Also
\[
 s^2+f(s)=3K^2-K+(x-K)^2\frac{x+2K}{x}-(x-K)-1/4+1/(4x).
\]
This yields the lower bound \(3K^2-K-1/2\). Take the interval \(I\) of \(N=\lfloor K^{2/5}\rfloor\) consecutive integers starting at \(\lceil K-1/2\rceil\). Throughout \(I\) the smooth cost is \(3K^2-K+O(N^2)\). It remains to approximate \(f(s)\) by an integer for one such \(s\).

Put \(e(y)=\exp(2\pi i y)\), \(B=\lfloor K^{1/20}\rfloor\), and \(S_j=\sum_{s\in I}e(j f(s))\) for \(1\le j<B\). The identity for the squared modulus gives
\[
 |S_j|^2=N+2\Re\sum_{d=1}^{N-1}\ \sum_{s,s+d\in I}e\big(j(f(s+d)-f(s))\big).
\]
For each lag \(d\), on the real interval of relevant arguments let \(g(y)=j(f(y+d)-f(y))\). Since \(f'''(y)=-6(2K^3+1/4)/(y+1/2)^4\), we have \(-g''(y)\asymp jd/K\) uniformly. Write \(\eta=jd/K\). The consecutive differences \(u_r=g(r+1)-g(r)\) decrease by amounts between two positive constant multiples of \(\eta\), by integrating the second derivative over a unit square. Their total variation is \(O(N\eta)=O(BN^2/K)=o(1)\).

Set \(\delta=\sqrt\eta\), uniformly \(o(1)\). At most one integer can lie within \(\delta\) of the range of the differences for large \(K\). There are \(O(1+\delta/\eta)=O(1/\delta)\) indices whose differences lie within \(\delta\) of an integer. Sum these trivially, and account separately for the final term with no outgoing difference. The others split into at most two consecutive stretches, each lying in one open unit interval at distance at least \(\delta\) from the integers (split at an integer crossing even if no index was deleted). On a stretch use
\[
 e(g(r))=\big(e(g(r))-e(g(r+1))\big)\,(1-e(u_r))^{-1}.
\]
The second factor is \((1+i\cot(\pi u_r))/2\); its magnitude and total variation are \(O(1/\delta)\) because its imaginary part is monotone there. Telescoping therefore bounds each stretch by \(O(1/\delta)\). This also covers lags with only one or two terms by the trivial bound. Summing the lag estimates yields
\[
 |S_j|^2\ll N+\sqrt{KN/j},\qquad
 \frac{|S_j|}{N}\ll N^{-1/2}+K^{-1/20}j^{-1/4}.
\]
Thus \(\sum_{j=1}^{B-1}|S_j|/N\ll BN^{-1/2}+K^{-1/20}B^{3/4}=o(1)\).

Expand \(F_B(y)=B^{-1}|\sum_{a=0}^{B-1}e(ay)|^2\). The constant coefficient is 1 and all other Fourier coefficients have magnitude at most 1 and frequencies of magnitude below \(B\). Hence the average of \(F_B(f(s))\) over \(I\) is \(1+o(1)\). For some \(s\) it is at least \(1/2\). The geometric-series estimate \(F_B(y)\le1/(4B\,\mathrm{dist}(y,\mathbb Z)^2)\) for nonintegers follows from \(|\sin\pi y|\ge2\,\mathrm{dist}(y,\mathbb Z)\). Consequently that \(s\) satisfies \(\mathrm{dist}(f(s),\mathbb Z)\ll B^{-1/2}\), also immediate if the value is already integral. Rounding \(f(s)>0\) to a nearest nonnegative integer \(t\) adds at most \((2s+2)|t-f(s)|=O(K^{39/40})\) to the smooth cost. Since \(N^2=O(K^{4/5})\), this proves the estimate and the asserted limit.

## Referee 3 report, version 1.2 (GPT family)

### Delta review — packet v1.2

AI checks only. **PASS for Theorem F, its corollary, the repaired lower-bound logic and both appendices. PASS WITH FIXES for the surrounding descriptions.** No mathematical gap found in the revised arguments. Keep the older differencing appendix in the referee record as an independent proof of the limit, not as a second proof of the sharper rate.

Seal checked before and after review. All 25 entries verified. SHA-256:

- SHA256SUMS: ff22790e11963219b26b480ae85debf8ca692797757cdf040233526cd5178e10
- PROOF.md: 238515fc3687c13c314f177897ef78c46dbc0ed76d82a000ad41f0272dd013fe
- STATEMENT.md: 0ee61103919fbb4de5f7b37b87f9e4a19323bb4f3bbfde8866e24af2f59d189a

#### Theorem F and corollary — PASS

PROOF.md:137–175,14–22. I re-derived the argument without using the earlier differencing proof. Throughout \(u\ge6\), \(n=u^{21}\), \(c=u^7\), \(2\kappa=(n-1)^{1/3}\), \(Y=3u^3/4\), and \(\delta=3/u\le1/2\). In particular \(\kappa>1\), needed in Step 1.

##### Rounding and curvature

For integer \(s\in[0,k]\), set \(d=2s+1,\ x=d/2,\ f=(k-s)/d=q_s+\phi\). For fixed \(s\), minimizing \(t+d|f-t|\) over nonnegative integers allows either adjacent integer, since the slopes on each side are \(1-d\le0\) and \(1+d>0\). Subtracting \(f\) gives the two penalties \(2s\phi\) and \((2s+2)(1-\phi)\). Their minimum is at most \((2x+1)\|f\|\), including \(s=0\) and \(\phi=0\).

For \(g=s^2+f\) one has
\[
 g-3\kappa^2+\kappa=(x-\kappa)^2(x+2\kappa)/x-(x-\kappa)-1/4+1/(4x).
\]
This follows from \(x^2+2\kappa^3/x-3\kappa^2=(x-\kappa)^2(x+2\kappa)/x\). At \(x\ge\kappa\) the ratio is at most 3 and the last three terms have nonpositive sum. This proves (F1). For the lower bound, \(t+d|f-t|\ge f\) for all \(s,t\ge0\), not just \(s\le k\). Replacing the ratio by 1 and completing the square gives \(E-3\kappa^2+\kappa\ge-1/2\).

With \(d=2s+1\), \(f=n/(2d)-1/2\). The three derivatives of \(\widetilde f=f-2s^2\) are \(-n/d^2-4s,\ 4n/d^3-4,\ -24n/d^4\). Integer values of \(s\) keep the same fractional part. For \(y=s-s_c\in[Y,2Y]\), \(2Y\le d-c=2y\le4Y\) and \(d\le c(1+\eta)\), \(\eta=3/u^4\). Factoring the difference of cubes yields
\[
 24Y/[c(1+\eta)^3]\le 4(d-c)(d^2+dc+c^2)/d^3
 \le12(d-c)/d\le48Y/c.
\]
These are (F2), with strictly positive lower bound. No Taylor approximation is needed.

##### Rational slope and progression

On the closed first half of the \(y\)-window the continuous derivative drops by at least \(\Lambda_0=12Y^2/(ce)>0\), where \(e=(1+\eta)^3\). With \(q=\lceil1/\Lambda_0\rceil\) the drop is at least \(1/q\). Taking \(p\) to be the ceiling of \(q\) times the lower derivative endpoint works even for negative values and exact equality. Thus \(p/q\) is attained at a unique \(s^*\) in that closed half, endpoints allowed. No coprimality is needed.

Let \(s_0=\lceil s^*\rceil,\ s_t=s_0+qt,\ A_t=\widetilde f(s_t)-pt\). Since \(0\le s_0-s^*<1\), (M1) places the entire interval \([s^*,s_T]\) in the (F2) window. For \(0\le t<T\), the mean-value point satisfies
\[
 qt\le s_t-s^*<\xi_t-s^*<s_{t+1}-s^*<qT+1.
\]
The integral from \(s^*\) to \(\xi_t\) thus only uses (F2) where proved. Since \(p=q\widetilde f'(s^*)\),
\[
 -q(qT+1)\omega_+\le A_{t+1}-A_t
 =q(\widetilde f'(\xi_t)-\widetilde f'(s^*))\le-q^2t\omega_- .
\]
The step is strictly negative even for \(t=0\), since \(\xi_0>s^*\). By (M2) its magnitude is at most \(2\delta\). Summing gives a drop at least \(q^2\omega_-T(T-1)/2\ge q^2\omega_-(T-1)^2/2\ge1\) by the definition of \(T\). The closed range contains an integer, including possible endpoint hits. Its two bracketing terms are at most \(2\delta\) apart, so one is within \(\delta\). Both \(pt\) and \(2s_t^2\) are integral; the property transfers back to \(f\).

##### Constants and domain

The two ceiling errors give
\[
 q\le Q=ue/6.75+1,\qquad
 qT+1\le L=2Q+1+u^2\sqrt e/3.
\]
Indeed \(\sqrt{2/\omega_-}=\sqrt{ce/(12Y)}=u^2\sqrt e/3\). The largest values of \(e,\ Q/u,\ L/u^2\) occur at the lower endpoint \(u=6\) because every variable term in those expressions is decreasing. The following comparisons were checked with exact rationals in delta_exact.py, using \(\sqrt{e_0}<1.003475\) by squaring.

| Quantity | Independent numerical value | Safe bound |
|---|---:|---:|
| \(e_0=(1+3/6^4)^3\) | 1.006960532 | < 1.00697 |
| \(q_1=e_0/6.75+1/6\) | 0.315846005 | < 0.31585 |
| \(l_1=q_1/3+1/36+\sqrt{e_0}/3\) | 0.467551190 | < 0.46756 |
| \(36q_1l_1\) | 5.316270309 | < 5.32 |
| \(y_1=1.125+l_1/6\) | 1.202925198 | < 1.20293 |

Thus \(L/u^2\le l_1<2.25\le3u/8\), proving (M1). As \(\omega_+=36/u^4\), (M2) follows from \(q(qT+1)\omega_+\le36q_1l_1/u<6/u\).

The selected \(y\) satisfies \(Y\le y\le1.5Y+L\le y_1u^3\). Also \(x=c/2+y\ge\kappa\) and \(0\le\tau=c/2-\kappa\le1/[6(n-1)^{2/3}]\le1/6\) by concavity of the cube root. The integer \(s\) is positive, and \(d\le c(1+\eta)<2c\le n\), so \(s\le k\). This justifies using (F1). Bounding \(x-\kappa=y+\tau\) and \(2x+1=c+2y+1\), multiplying by \(u\), and dividing numerator and denominator by \(u^7\) gives the expression in line 173. Uniformly from \(u=6\):
\[
 y_1+1/(6u^3)<1.20371,\quad
 1+2y_1/u^4+1/u^7<1.00186,\quad
 1/2-1/(6u^7)>0.49999 .
\]
The tight middle bound is valid even after replacing \(y_1\) by 1.20293: its resulting left side at 6 is \(1752854161/1749600000\). The final rounded quotient is exactly \(73523332923/4999900000=14.70496068\ldots<14.71<15\). No inference from sampled numerics is needed.

##### Translation and limit

Exactly \(k^2/2=n^2/8-n/4+1/8,\ 3\kappa^2/2=3(n-1)^{2/3}/8,\ \kappa/2=(n-1)^{1/3}/4\). The difference from the bracket in the corollary is \(\kappa\theta_k/2\), between \(-1/4\) and \(15c/(4u)=(15/4)n^{2/7}\). Replacing the powers of \(n-1\) by those of \(n\) changes the expression by \(O(n^{-1/3})\), and the constant \(1/8\) is absorbed in \(O(n^{2/7})\). Since \(2/7<1/3\), the normalized coefficient converges to \(-1/4\). No positive assertion of nonconvergence remains in PROOF.md, STATEMENT.md or README.md. STATEMENT.md:45 explicitly negates the former claim.

#### Section 6 and conds5.py — PASS

The previous circular step is fixed. Lines 110–117 apply (N1), then (N0) to the actual \(b\): \(s+2b\le4D-3s\) and \(2s+2b\le4D-2s\). The (N2) levels meet (B1) and the worst \(b=0\) condition since \(s\le D\), and allow \(k\ge s+2b+h\). Taking the minimum with \(D\) is safe. Every retained candidate index through \(s^*\) receives all of (N3) before the mean bound, skip, or \(b^*\). Thus no use of Lemma D precedes its hypotheses. For \(s=0\) use A and the elementary mean bound. The remark holds: \(D\le k/4,\ s^2+s<k/2\) imply \(D_s<3k/4\) and \(D+D_s<k\). Also \(2s^2+2s\ge5s+4\) for \(s\ge3\); otherwise \(5s+4\le14<101\). Hence \((k-s)(k-D_s)>(k-s)k/4>(s+1)k\).

In the analytic range \(\kappa\ge20\), \(4D\le12.8\kappa^2<k\) and \(D+D_s\le9.82\kappa^2<k\); the (N3) product also follows by the remark. The stated denominator bound follows from \(1/(1-6.84/80)<1.094\). The repaired 2.42 coefficient is valid by squaring, and \(6-1.78-2.42=1.80\). The parenthetical decimal 2.4104 at line 126 is rounded, so write \(\approx\), not exact equality.

Code correspondence:

- Lines 8–14 of code/conds5.py compute \(E\) exactly, since the \(s=0\) cost \(k\) excludes every \(s^2>k\).
- Lines 26–38 check \(D\), (N1), (N0), enumerate all admissible positive levels for (N2) until its first monotone test fails, and retain the tightest bound including \(D\).
- Lines 39–49 check all three (N3) conditions before computing the rational mean cap, skipping, or flooring \(2(l^*-s)\).
- Lines 16–24 and 50–56 implement both strict comparisons, omitting (V) only for \(s=0\). The two slacks are affine in either variable with the other fixed. The corner test covers a rectangle containing the required region; failing it triggers every integer \(b\) and both endpoints in \(l\). There is no rounding of the strict tests.

Replays yielded zero failures over 101–20,000 and 20,001–33,000, 10,008 and 6,180 skips respectively, 530 and zero per-\(b\) fallbacks and no (N2) fallback. The expected 56 failures over 2–100 are outside this checker's proof range and are handled separately. **Operational caveat:** lines 59–68 print failures but do not exit nonzero for them. Read the failure count, not just process status.

#### Appendices — PASS

Appendix A:231–243 uses the zero dummy to represent both real sizes, and sliding fixes signs within each profile because changes are strictly below \(2\nu_0\). Both line 65 and line 233 now correctly say that two same-side gaps require \(2B\le k\), impossible since \(2B\ge k+1\). With one cut every low count is feasible, the half-count parity obstruction works, and the exchange decreases the sum. With two cuts the feasible \(q\)'s form an interval. At \(\lfloor b/2\rfloor\) the middle count is exactly as stated for both parities of \(a-b\). For even difference \(m\ge1\) is odd; for odd difference \(m\ge2\) is even. Thus the claimed count is within \([1,m+1]\) even at the smallest sizes. Consecutive feasible profiles guarantee two selected middle positions and one available entry on either side. Sliding permits choosing the dummy and a real middle. The interval \([\ell-D,D-h']\) contains \(z\) and is invariant under \(z\mapsto\ell-h'-z\). Hence the exchange has magnitude at most \(D<B\). Complementation rules out even difference; with odd difference a middle-to-low exchange fixes the orientation. Both real sizes follow without assuming every profile realizes both sizes.

Appendix B:247–249 is correct for negative totals with floor division, \(t=0,r\), and the empty-list convention. The split at \(x_t\le v\) versus \(x_t\ge v+1\) gives precisely the two candidate upper bounds. For highs the largest \(q\) indegrees have sum at least \(H_0-f(b,H_0,b-q)\), so their centered sum is at most \(qk-H_0+f(b,H_0,b-q)\). Adding the low contribution \(f(a,L_0,s+q)-(s+q)k\) and the middle bound yields exactly \(Z\) with the correct inequality direction.

#### Remaining diff and editorial fixes — PASS WITH FIXES

I compared both documents directly against v1.0, not just against REVISIONS.md. In addition to the substantive Section 6, Section 8 and appendix changes, PROOF.md:87,90,98 clarify domain and nonempty-set requirements; line 142 corrects the formerly missing \(-1/4\) for the cube subsequence; lines 177–223 add numerical evidence and revised replay instructions. The exact formula, reduction, construction, sign persistence, integrality and final contradiction are unchanged mathematically. The residual proof changes its balancing reference and clarifies maxh. STATEMENT.md:45 changes the asymptotic claim substantively; its other edits are attribution, headings, status or references.

Suggested small fixes, none affecting the theorem:

- STATEMENT.md:45: replace “The s-term is” by “The minimum \(E(k)\) is.” The assertion is false for an arbitrary \(s\), for example \(s=0\) costs \(k\). Say “the normalized coefficient converges” rather than implying all lower-order fluctuations disappear.
- PROOF.md:87: (N2) applies at the initial bounding level, not necessarily at every use of Lemma C. For a standalone justification, (B1) and \(s\le D\) give \(k-s-h>2D+h^2-s\ge0\) directly. The current text is sufficient at the initial level and the later application has positive sizes independently.
- PROOF.md:175: say “has a cubic Taylor approximation after subtracting \(2s^2\)” rather than “is ... a cubic”. The cubic coefficient at \(s_c\) is indeed \(-4/c\) but the fourth derivative is nonzero.
- PROOF.md:211: “checks each asserted inequality” overstates code/lemma_check.py. It checks actual step sizes, a hit, and the relaxed 15 bound, not each intermediate majorant such as (M2) or a separate 14.71 assertion. Use “checks key consequences of the construction.” This simulation is expressly non-probative.

#### Comparison with the earlier argument — PASS

Keep the v1.0 appendix unchanged as independent evidence for convergence in the referee record. It bounds exponential sums by lag differencing and uses a nonnegative trigonometric kernel to find an integer approximation, giving \(O(\kappa^{39/40})\) for \(E\), or \(O(n^{13/40})\) for \(P\). The new argument subtracts an integer-valued quadratic, selects a rational derivative, and forces a direct crossing along an arithmetic progression. It proves \(O(\kappa^{6/7})\), equivalently \(O(n^{2/7})\), with explicit constants and threshold. The older argument is not a proof of that sharper rate. Use only the new route in the main packet.

#### Run record

Times from date -u, 2026-12-20 UTC. Commands used python3 -B under a 3,000,000 KiB virtual-memory ceiling. No packet files or previous report were changed.

- 02:41:13: manifest and all hashes checked. A repeat check after the replay also passed.
- 02:41:30–02:43:34: code/conds5.py on 2–100, 101–20,000 and 20,001–33,000, each process exit 0. See delta_conds.log for the distinct mathematical outcomes.
- 02:43:43–02:43:44: delta_exact.py, exit 0. Exact rational checks of the displayed constant bounds, plus 98 cases \(n=u^{21}\), odd integers \(7\le u\le201\), spanning 22,467 progression points. Integer monotone search determined \(\lceil s^*\rceil\) directly. See delta_exact.log. An earlier draft test at 02:43:37 used the unnecessarily loose \(\kappa\ge c/2-1/6\) inside a squared term and failed to certify \(u=9\). The rerun used the exact enclosure \(c/2-1/(2c^2)\le\kappa\le c/2\), verified by cubing. That test issue was not a failed inequality in Theorem F. The special cases are a cross-check, not the uniform proof.


## Lean record (20 December 2026)

- Statement file: `lean/Challenge.lean`, written by the coordinator from the Theorem of the packet and the source's definitions, locked at 03:10 UTC (sha256 8b0e611753b83e20859160f8c96ffd958693a0e4f9c05be5f3695a96391a4292). The definitions `Tournament`, `arcsFrom`, `cutValue` are byte-identical to those of the locked statement file of item 191 (`../cuts_all_18070/lean/Challenge.lean`); new are `partitionNumber` (the supremum of `cutValue` over all subsets), `minPartition` and `E`.
- Fidelity referee (Opus family; the Lean proof author is GPT family): PASS WITH NOTES (`lean/REFEREE_statement_fidelity.md`). Note: the statements have the hypothesis k ≥ 1, so the trivial order n = 1 is left out. It ran its own sanity file (`lean/fidelity_check/`).
- Threshold note: the plan first used the analytic range of the written proof (k ≥ 32,000). `lean/THRESHOLD_NOTE.md` shows that the analytic argument holds from k = 6,912 = 4·12³; a Gemini-family referee checked it (`lean/REFEREE_threshold_note.md`, PASS), and the coordinator recomputed the margin (3.833 at κ₀ = 12; −0.706 at κ₀ = 11). In the Lean proof this is the theorem `large_numhyp`.
- Proof author: the GPT-family agent that wrote the packet. 94 Lean source files (21 lemma modules, 15 checker-certificate files, 56 tree-certificate files, `Statements.lean`, `Main.lean`); `Main.lean` proves the four theorems with the same statements from `upper_main`, `lower_main` and `exact_of_bounds` (`Lemmas/Final.lean`). The coordinator read `Main.lean` and the case split of `lower_main`, `lower_small` and `lower_mid` and found it as described in `lean/PROVER_README.md`; the coordinator did not read every lemma file.
- Strict gate (`lean/gate.log`, finished about 09:32 UTC): lock, source scan, build, axioms, statement comparison, relock and comparator all PASS. Comparator in strict mode: the kernels nanoda, the Lean paranoid kernel, lean4lean (43,484 declarations), nanoda again, con-leche (43,487 declarations), con-ron and the Lean default kernel all accept. The gate ran 3 h 5 min.
- Coordinator replay (`lean/gate_coordinator_replay_plain.log`, finished 08:31 UTC): a second copy of the project with the coordinator's own copy of the locked statement file; the plain gate PASS (seven checks; nanoda kernel and Lean default kernel accept; axioms propext, Classical.choice, Quot.sound for all four theorems, `lean/axioms.txt`). The proof sources are identical in both copies (`lean/SRC_SHA256SUMS`).
- Not in Lean: Theorem F (the fourth-order term and its error bound), and everything in item 237.
- Limits of this record: AI checks only. The gate checks that the proof proves the locked statements; it does not check that the statements are the right ones. That rests on the fidelity referee and on the coordinator's read.
