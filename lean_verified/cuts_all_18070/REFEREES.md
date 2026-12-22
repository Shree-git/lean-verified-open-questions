# Referee and gate record: cuts_all_18070

## Coordinator record

- Author of the note and of the packet's programs: GPT-family agent (the author of items 186 and 190).
- Source: K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, "Maximum cuts of tournaments", arXiv:2612.18070v1 (listed 14 December 2026). B(T) is the maximum over bisections (parts of sizes k and k + 1 for n = 2k + 1) of the smaller of the two directional crossing-arc counts; B(n) is the minimum of B(T) over tournaments of order n. The source determines B(n) for even n, and for odd n proves n^2/8 - n/4 + sqrt(n)/2 - 3 <= B(n) (Theorem 2) and an upper bound with a term 2 n^{1/4} (Theorem 3), with equality to within a constant at odd squares.
- Claim (final version 1.1), class FULL: for every odd n = 2k + 1 >= 3, B(n) = (k^2 + C(n) - 1)/2, where C(n) is the minimum over positive odd x, y of (x + y + |n - xy|)/2. With the source's even case this gives B(n) for every n. Not claimed: the source's belief that the excess over n^2/8 - n/4 + sqrt(n)/2 is of order n^{1/4} infinitely often (by the formula this is a question on odd almost squares; see item 190).
- Method. Upper bound: the source's construction for products at most n and a new variant for products above n. Lower bound: B(T) depends only on the score sequence; with d = k - 2 mu and D = C(n) - 3, a tournament with d <= D has a score list with at most two large gaps (dummy-zero and gap lemma), the sign of every bisection is determined by its block counts (sign lemma), and an order-statistic argument gives a contradiction when k > 4D. This covers every odd n >= 23 except 23, 29, 31, 33, 39, 41 and 71; for these a balancing lemma reduces the problem to 106,845 group summaries, each excluded by an exact computation. Odd n <= 21: enumeration of all score sequences.
- Version history: version 1 passed three referees with no required fix. Version 1.1 changes wording and documentation only (optional findings of two referees); the coordinator's `diff` shows that every program and transcript is unchanged.
- Novelty gate (Gemini family, 14 December 2026, 21:45 to 21:52 UTC): UNTOUCHED. The source stays at version 1 with no follow-up; none of its 27 references and none of the papers on cuts and bisections of digraphs and tournaments that the gate read has an exact formula for odd n; no claim in the 20 channels. Not read: two paywalled papers (Hou-Wu-Yan 2017, Hou-Wu 2018; abstracts and later restatements only), one unpublished manuscript named by the source, direct OEIS search (blocked; an indexed search for 1, 3, 6, 9, 14, 20, 26, 34, 43, 52 found nothing).
- Referee 1 (Gemini family): PASS, no finding. Every step re-derived; own programs: C(n), the parameter facts and the list of the seven residual orders for all odd n in [23, 1000001]; own exhaustion with the same counts; own enumeration of score sequences for n <= 19; brute-force test of the structural lemmas for k = 3..6.
- Referee 2 (Opus family): PASS, three optional wording findings. Line-by-line table; own full enumeration without pruning at n = 21 and n = 23 (11,605,141,649 score sequences, B(23) = 63); own exhaustion with the same counts; a negative control (with D replaced by the true value the exhaustion leaves survivors, so it is not vacuous); a stress test of the lemmas on 16,718 score lists; own replay of the certificates; 12 own tamper tests.
- Referee 3 (Opus family, blind to the other reports): PASS, five optional findings. Reduction checked on all 2,097,152 labelled tournaments of orders 3, 5, 7; the construction as explicit arc matrices for 294 minimizing pairs (n <= 201) and 7,283 pairs (n <= 121); every step of the lower bound re-derived; own exhaustion with the same counts and a negative control; searches for a counterexample at n = 23..401 (none); mutations with a forged manifest, all rejected by the mathematical layer of `CHECK.sh`.
- Coordinator checks: own line-by-line read of the whole lower bound; own programs with no packet code (`referee/coordinator/`): the seven residual orders and all 106,845 exclusions reproduced, the parameter facts to n = 200001, the balancing lemma and the structural lemmas by brute force on small cases, and exact B(n) for odd n <= 23 by enumeration of every score sequence with no pruning (B(23) = 63). The packet's `CHECK.sh` run on both versions (exit code 0). Rerun of referee programs.
- Later channel check (14 December, 21:55 UTC and before the commit): the repository 1337isnot1337/solved-conjectures (both branches and its issues) has no item on tournament bisections.
- Lean: a statement file for the exact formula (definitions from the source) passed a fidelity referee of another model family and is locked; the proof is in work and is NOT part of this item.
- Limits: AI checks only. Not Lean-verified. Not peer reviewed. No priority claim. This is a large claim on a paper that is one day old: an expert read is recommended, and the authors or other groups can have the same result in work that is not public.

## Referee 1 report (Gemini family)

### Independent Referee Report: `CUTS_EXACT_ALL_v1.tar.gz`

- **Archive SHA-256**: `9d9b8dbf8786ca8ef41b1d990e5a9a90cd11fcf9013088f56943ad2797868ef0` (verified exact match)
- **Source paper**: `arXiv:2612.18070v1` (`main.tex` Theorem 2, line 614)
- **Verdict**: **PASS** (0 P1, 0 P2, 0 P3)

---

#### Executive Summary

The threshold-free proof of \(\mathscr{B}(n) = (k^2 + C(n) - 1)/2\) for **every** odd \(n = 2k+1 \ge 3\) is **mathematically complete, airtight, and computationally verified**. Every step of the lower bound—parity reduction, parameter inequalities (2), dummy-zero & block-gap lemma, central-layer sign lemma (both one-break and two-break with truncated profiles), the order-statistic argument for \(k > 4D\), the balancing lemma and 106,845-summary residual exhaustion for the 7 orders \(\{23, 29, 31, 33, 39, 41, 71\}\), and the small-order Landau enumeration through \(n = 23\)—is **PROVED** with zero gaps.

---

#### Findings

- **P1**: None.
- **P2**: None.
- **P3**: None.

---

#### (1) Lower Bound: Line-by-Line Audit (`NOTE.md:61–175`)

| Step & Lines | Status | Independent Re-derivation & Edge-Case Audit |
|---|---|---|
| Parity & counterexample reduction (`NOTE.md:63–72`) | **PROVED** | For odd \(x = 2u+1, y = 2v+1\): \((x+y+|n-xy|)/2 - 1 = u + v + |k - u - v - 2uv| \equiv k \pmod 2\). Since \(d = k - 2\mu \equiv k \pmod 2\), any counterexample (\(d < C - 1\)) satisfies \(d \le C - 3 = D\), hence \(2\mu = k - d \ge k - D = B\) and \(\mu \ge B/2 = \nu\). |
| Parameter facts (2) for \(n \ge 121\) (\(w \ge 11\)) analytically (`NOTE.md:73–84`) | **PROVED** | Set \(H = \lceil w \rceil < w + 1\), \(r_0 = \sqrt{H^2 - n} < \sqrt{2w+1}\). Let \(u \ge 0\) be the nearest integer to \(r_0\) of parity opposite to \(H\). Even when \(H\) is even and \(r_0 \in [0, 1)\), \(u = 1\) satisfies \(|u - r_0| = 1 - r_0 \le 1\); in all cases \(|u - r_0| \le 1\) and \(0 \le u < \sqrt{2w+1} + 1 < w \le H\) (since \((w-1)^2 - (2w+1) = w(w-4) > 0\) for \(w \ge 11\)). Hence \(H \pm u\) are positive odd integers with \(|H^2 - n - u^2| = |u - r_0|(u + r_0) \le 2\sqrt{2w+1} + 1\), giving \(D = C - 3 \le w - 3/2 + \sqrt{2w+1}\). At \(w = 11 + r\) (\(r \ge 0\)): (i) \((3w/10 + 3/2)^2 - (2w+1) = (9r^2 + 88r + 4)/100 > 0 \implies D \le 13w/10\); (ii) \(k - 4D - 1 \ge (5w^2 - 52w - 15)/10 = (5r^2 + 58r + 18)/10 > 0 \implies k > 4D\); (iii) \(5k - 2D - (D+1)^2 \ge (81w^2 - 520w - 350)/100 = (81r^2 + 1262r + 3731)/100 > 0\). Also \(D \ge w - 3 \ge 8 \ge 0\). Every coefficient in `NOTE.md:83` is exact. |
| Dummy zero, ties, within-block connectivity, 1 or 2 breaks (`NOTE.md:85–99`) | **PROVED** | Appending a distinguished dummy of score \(0\) makes every \((k+1)\)-subset of the \(2k+2\) augmented positions correspond to either a real \(k\)-subset (if dummy chosen) or a real \((k+1)\)-subset (if omitted), so every augmented \((k+1)\)-sum lies in \((-\infty, -\nu] \cup [\nu, \infty)\). Ties at \(0\) have adjacent difference \(0 < B\) (\(B = k - D > D \ge 0 \implies B \ge 1\)), so all real zeros stay in the dummy's block regardless of tie-breaking. Sliding selected positions left inside a block uses adjacent swaps of size \(< B = 2\nu\), preserving sign. Because \(0\) is present, no adjacent pair strictly straddles \(0\); two breaks on one side would require length \(\ge 2B = 2(k-D) > k\), impossible since \(k > 2D\). Zero breaks contradicts complementation. Hence 1 or 2 breaks. Internal arcs give \(a, b \le 2D + 1\), and \(k > 2D \implies k \ge 2D + 1 \implies m = 2k + 1 - a - b \ge 2k + 1 - 4D - 2 = 2(k - 2D) - 1 \ge 1\). |
| Central-layer signs: one break (`NOTE.md:104–107`) | **PROVED** | Here \(b = 0\), \(1 \le a \le 2D + 1 \le k\), so \(2k + 2 - a \ge k + 2 > k + 1\) and every \(0 \le j \le a\) is feasible. Complementation rules out even \(a\), giving \(a = 2s + 1\) (\(s \ge 0\), including \(s = 0\)). Swapping a selected non-low for a spare low at \(j = s\) strictly decreases the sum (gap \(\ge B > 0\)) into the complementary layer \(j = s + 1\), forcing \(S \ge \nu\) at \(s\) and \(S \le -\nu\) at \(s + 1\). |
| Central-layer signs: two breaks & truncated profiles (`NOTE.md:108–131`) | **PROVED** | Both gaps give \(\ell - D \le z \le D - h\) for all \(\ell \in L, h \in J, z \in M\). Replacing `{dummy, one real middle}` by `{one low, one high}` preserves size \(k+1\) and index, and changes the sum by \(\ell - h - z \in [\ell - D, D - h] \subseteq [-D, D]\), of magnitude \(\le D < B = 2\nu\), hence preserving sign. At \(q = \lfloor b/2 \rfloor\) with \(a - b = 2s + \varepsilon\) (\(\varepsilon \in \{0, 1\}\)), the augmented middle count is \(k + 1 - s - 2q = (m + \varepsilon + 1)/2 + (b \bmod 2)\). Even at the smallest possible \(m\) (\(m = 1\) for \(\varepsilon = 0\); \(m = 2\) for \(\varepsilon = 1\)) and \(b \bmod 2 = 1\), this lies in \([1, m + 1]\), so the feasible interval is nonempty. Whenever \(q, q+1\) are both feasible, the \(q\)-profile selects \(\ge 2\) augmented middles, which by within-block connectivity can include the dummy and a real middle, linking all feasible profiles to constant sign. Thus \(\varepsilon = 0\) contradicts complementation, forcing \(\varepsilon = 1\), \(a = b + 2s + 1\), \(m = 2(k - s - b)\), and swapping a selected augmented middle for a spare low at \(q = \lfloor b/2 \rfloor\) (valid since \(a - s - q \ge s + 1 \ge 1\)) forces (3). |
| Order-statistic argument for \(k > 4D\): (4), (5), \(U, V\) bounds (`NOTE.md:132–160`) | **PROVED** | With \(p = k - s\), \(y = m - p = p - 2b\), \(\delta = D - l \ge 0\), \(b \le 2(l - s)\), and \(k \ge 4D + 1\): \(p \ge y = k - s - 2b \ge k - 4l + 3s = (k - 4D) + 4\delta + 3s \ge 4\delta + 1 > 0\) (so \(p < m\) strictly; \(p = y\) occurs iff \(b = 0\)). Uniform averaging over \(\binom{a}{s}\) and \(\binom{a}{s+1}\) low subsets gives \(s(l - k) + pU \ge \nu\) and \((s+1)(k - l) - pV \ge \nu\); adding gives \(p(V - U) \le k - l - 2\nu = D - l = \delta\) (Eq. 5). Exact expansions: (i) \(4p(U - s) + 3p = 4pU - (4s - 3)(k - s) \ge (2k - 2D + 4sk - 4sl) - (4sk - 4s^2 - 3k + 3s) = 5k - 2D - 4s(l - s) - 3s = 5k - 2D - (D+1)^2 + (D+1-2s)^2 + 4s(D-l) + s \ge 0\); (ii) \(4p(s - V) + 3p = (4s+3)(k-s) - 4pV \ge (4sk - 4s^2 + 3k - 3s) + (2k - 2D - 4sk - 4k + 4sl + 4l) = 4(s+1)(l-s) + k - 2D + s \ge 0\). Thus \(s - 3/4 \le U \le V \le s + 3/4\). |
| Integrality step \(U \le s \le V\) (`NOTE.md:162`) | **PROVED** | If \(U > s\), the \(p\)-th smallest middle score is \(\ge s + 1\), so all last \(y\) middle scores are \(\ge s + 1\). Since \(p - y = 2b \ge 0\), the largest \(p - y\) of the first \(p\) have sum \(\ge (p - y)U\) (trivially \(0\) when \(p = y\), i.e., \(b = 0\)), giving \(pV \ge y(s + 1) + (p - y)U \implies p(V - U) \ge y(s + 1 - U) \ge y/4 > \delta\), contradicting (5). Symmetrically \(V < s\) gives \(pU \le y(s - 1) + (p - y)V \implies p(V - U) \ge y(V - s + 1) \ge y/4 > \delta\), contradicting (5). |
| Two final sets & contradiction (`NOTE.md:164–175`) | **PROVED** | With \(j\) the \((s+1)\)-st smallest low out-degree and \(t = j - s\): (\(s\) smallest lows + bottom \(p\) middles) gives \(0 < \nu \le s(j - k) + pU \le s(j - k) + ps = st\), forcing \(s \ge 1, t \ge 1\); (\(s + 1\) largest lows + top \(p\) middles) gives \(\nu \le (s+1)(k - j) - pV \le k - j - st\). With \(2\nu = k - D\), these give \(D \ge j + |k - j - 2st| = j + |n - (2s+1)(2t+1)|/2 \ge C(n) - 1\), contradicting \(D = C(n) - 3\). |

No counterexample was found to any lemma under any edge case (ties around \(0\), \(b = 0\), \(s = 0\), \(m = 1, 2\), \(p = y\)).

---

#### (2) Balancing Lemma & Necessity of Enumerated Conditions (`NOTE.md:176–215`)

- **Balancing lemma (`NOTE.md:180–188`)**: **PROVED**. For any integer list of length \(r > 0\) and sum \(A = rv + u\) (\(0 \le u < r\), floor division including \(A < 0\)), transferring \(1\) from a maximum to a minimum when \(\max - \min \ge 2\) strictly decreases \(\sum x_i^2\) by \(2(\max - \min) - 2 \ge 2\) and cannot decrease the minimum \(t\)-subset sum for any \(0 \le t \le r\) (any \(t\)-subset containing only the max was \(\ge 2\) above the swap-with-min subset, so after \(-1\) it remains \(>\) the old minimum). The unique terminal list has \(r - u\) copies of \(v\) and \(u\) copies of \(v + 1\), whose first \(t\) entries sum to \(f(r, A, t) = tv + \max(0, t - r + u)\).
- **Necessity of every enumerated condition (`NOTE.md:190–203`)**: **PROVED**. For all 7 residual orders, \(k > 2D\) holds, so (3) applies: \(1 \le a \le 2D + 1\), \(0 \le b < a\), \(a - b = 2s + 1\) odd, \(\binom{a}{2} \le L_0 \le aD\), \(\binom{b}{2} \le H_0 \le bD\), \(M_0 = (a - b)k - L_0 + H_0\). For every feasible profile \((q, i)\) with \(i \in \{0, 1\}\), \(0 \le q \le b\), \(0 \le t = k + i - s - 2q \le m\), the least achievable score at index \(s\) is bounded above by \(Z = -sk + f(a, L_0, s + q) + f(b, H_0, b - q) - H_0 + f(m, M_0, t)\) (including \(b = q = 0\) with \(f(0, 0, 0) = 0\)). Strict inequality \(2Z < k - D\) contradicts (3) without assuming realizability of the balanced lists.

---

#### (3) Independent Computational Verification (`ref_exact_all.cpp`, `ref_exact_all.log`, `ref_random_blocks.py`, `ref_random_blocks.log`)

Written completely from scratch without importing or copying any packet code:

- **(3a) All 499,990 odd orders \(n \in [23, 1000001]\)**: Computed exact \(C(n)\) and \(D = C(n) - 3\). Verified parity \((C - 1 - k) \equiv 0 \pmod 2\) and all three parameter facts (2) (`D >= 0`, `k > 2D`, `5k - 2D >= (D+1)^2`) for **every** odd \(n \in [23, 1000001]\). Confirmed that the set of odd orders with \(k \le 4D\) is **exact**: `{23, 29, 31, 33, 39, 41, 71}` (7 orders total).
- **(3b) Independent residual exhaustion**: Re-implemented \(f(r, A, t)\) and full tuple enumeration from scratch. Exact match on every order and total:
  - `n=23: 324/324`, `n=29: 1225/1225`, `n=31: 3721/3721`, `n=33: 1225/1225`, `n=39: 3721/3721`, `n=41: 9604/9604`, `n=71: 87025/87025`; grand total **106,845 / 106,845** strict exclusions.
- **(3c) Independent Landau score-sequence enumeration for odd \(n = 3..19\)**: Re-implemented exact Landau count + bitset-DP search from scratch; all 9 odd orders (`n = 3, 5, 7, 9, 11, 13, 15, 17, 19`) match `seen + pruned == total`, exact counts (`2` through `73,996,100`), optimal \(\mu\), and \(\mathscr{B}(n) = (k^2 + C(n) - 1)/2\).
- **(3d) Brute-force random & edge-case tests of the structural lemmas (`k = 3, 4, 5, 6`)**: Generated random and targeted zero-sum integer lists in \([-k, k]^{2k+1}\) and checked ALL \(\binom{2k+2}{k+1}\) augmented subsets by brute force. Verified **168** distinct qualifying lists satisfying \(k > 2D\) (`1-break = 61`, `2-breaks = 107`, `s = 0` cases `= 107`, `b = 0` cases `= 61`, `ties-at-zero = 3`): **0 failures** on break count, odd parity of \(a - b\), and sign constancy/polarity on layers \(s\) and \(s + 1\).

---

#### (4) Verifier Suite Audit (`CHECK.sh`, `replay.py`, `residual.cpp`, `scores.cpp`, `tamper.py`)

- Executed `./CHECK.sh` in a clean extraction (`check_sh.log`, exit code **0**):
  - `scores.cpp`: Bit widths and pruning rule audited and confirmed sound. Since real centered scores lie in \([-k, k]\) and the dummy \(0\) prevents any adjacent gap from exceeding \(k\), every tournament satisfies \(2\mu \le k\) (else 0 breaks contradicts complementation). At \(N = 23\) (\(k = 11\)), the highest needed bit is \(k^2 + \lfloor k/2 \rfloor = 126 < 128\); `U = __uint128_t` left-shifts by \(0 \le x \le 22 < 128\) are well-defined and nonnegative degrees cannot shift truncated bits back down. Pruning when `reach[p][k] & target(best)` is exact because any completion inherits the prefix's \(k\)-subset, and `seen + pruned == count` accounts for all \(11,605,141,649\) sequences at \(n = 23\).
  - `residual.cpp`: Exact integer floor division for possibly negative totals (`if (total % size < 0) --q`), zero floating-point arithmetic, compiles cleanly at `-O2` and `-O3 -DNDEBUG`, and reproduces all 7 `order-*.txt` files byte-for-byte.
  - `replay.py`: Independently enumerates \((b, s)\) and excess totals above internal-arc minima, verifies exact coverage (no duplicates, missing, or extraneous summaries), constructs explicit balanced centered lists, checks strict inequality \(2z < k - D\), independently verifies Landau counts via reverse recursion, and checks small-order witnesses with unbounded Python sets.
  - `tamper.py`: 36/36 distinct controlled rejection codes pass in both normal and `-O` modes, covering algebraic proof mutations, residual certificate mutations (including equality non-exclusion `rc=53`), witness mutations, and manifest/pin tampering.

---

#### What Could Not Be Checked

- Independent re-execution of exhaustive Landau score-sequence enumeration at \(n = 21\) and \(n = 23\) in our own C++ program (our independent C++ enumeration ran through \(n = 19\); \(n = 21\) and \(n = 23\) were audited by inspecting `scores.cpp` and `replay.py` line-by-line and running `./CHECK.sh`, which recompiled and ran `scores.cpp` at `-O2` and `-O3 -DNDEBUG` and matched `scores.txt` byte-for-byte; note also that \(n = 23\) is independently proved by the residual exhaustion).

## Referee 2 report (Opus family)

### Referee report: CUTS_EXACT_ALL_v1 (referee 2, Opus family)

Packet: version 1. The archive sha256 `9d9b8dbf…868ef0` matches. I worked only in copies; both are byte-identical to the packet, and SHA256SUMS passes.
`CHECK.sh` exits 0 in 48 s and ends with `CUTS EXACT ALL FINAL PASS` (`referee/referee2/logs/CHECK.log`). Its tamper run reports 36 distinct codes.
Source: arXiv 2612.18070v1 main.tex (sha ac2db0b9…f890fa). Line 614 is Theorem 2 and is quoted verbatim at NOTE:12; line 673 is the belief, as stated at NOTE:20.

#### Verdict

**PASS.** There are no P1 or P2 findings, only optional P3 wording items.

The exact formula B(n) = (k² + C(n) − 1)/2 is proved for every odd n ≥ 3:

- Construction: every n.
- Exhaustive enumeration: 3 ≤ n ≤ 21, plus a check at 23.
- Gap/sign lemmas and the order-statistic argument: n ≥ 23 with k > 4D.
- Gap/sign lemmas and summary exhaustion: the seven residual orders.

I re-derived every inequality and reproduced every finite computation with my own code.

#### Upper bound (NOTE:44–59)

This is the same text I passed in cuts_add, now with my fixes. NOTE:49 derives e ≤ st, and hence λ ≥ e, from the pair (1, n). NOTE:59 has the reworded st − e remark. I re-ran the 10 + 10 construction cone steps under my own SymPy kernel. **PROVED.**

#### Lower bound, line by line

| NOTE line | Claim | Status | Re-derivation / remark |
|---|---|---|---|
| 16, 20 | minimum exists; C ≥ w | PROVED | cost ≥ (x+y)/2 forces x+y ≤ n+1. If P < n then w − √P = (n−P)/(w+√P) ≤ (n−P)/2 since w+√P ≥ 2. |
| 37–41 (1) | B(T) = (k²+d)/2 | PROVED | S(V) = 0; crossing difference 2S(X). |
| 65–71 | parity, D = C−3, μ ≥ ν | PROVED | C−1 = u+v+\|k−u−v−2uv\| ≡ k, and d = k−2μ ≡ k. So d ≤ C−2 forces d ≤ C−3. B = k−D is even and ν = B/2 is an integer. |
| 75–77 (2) finite | D ≥ 0, k > 2D, 5k−2D ≥ (D+1)², and k ≤ 4D exactly at 23, 29, 31, 33, 39, 41, 71 | PROVED | `ranges.cpp` (my own C(n), validated against brute force for n ≤ 3001) checks every odd n in [23, 10⁶]. (2) never fails, exactly these seven orders have k ≤ 4D, and min(k − 4D) over 121 ≤ n ≤ 10⁶ is 16. |
| 79–83 (2) analytic, n ≥ 121 | D ≤ w − 3/2 + √(2w+1) ≤ 13w/10, then (2) and k > 4D | PROVED | H² − n ∈ [0, 2w+1). u has the opposite parity to H, with \|u − r\| ≤ 1, so \|r² − u²\| ≤ 2r+1. u < w ⟸ (w−1)² > 2w+1. At w = 11+r: (3w/10+3/2)² − (2w+1) = (9r²+88r+4)/100. Substituting D ≤ 13w/10 (both expressions decrease in D ≥ 0): k − 4D − 1 ≥ r²/2 + 5.8r + 1.8, and 5k − 2D − (D+1)² ≥ (81r²+1262r+3731)/100. All expanded by hand and in SymPy. |
| 87 | every (k+1)-choice of the augmented list is a real k-set (dummy chosen) or (k+1)-set, with \|sum\| ≥ ν; complementation negates; a change < B = 2ν keeps the sign | PROVED | min over (k+1)-sets equals μ by S(V) = 0, and the dummy adds 0. |
| 89 | within a block the sign depends only on block counts | PROVED | Each slide swaps a selected position with the unselected position immediately to its left in sorted order inside the block. The change is the adjacent gap, < B. Multiplicities give gaps of 0, and the dummy is just an entry with value 0. With no break, complementation contradicts constancy. |
| 91 | every gap lies in [−k,0] or [0,k]; at most one break per side; one or two breaks | PROVED | All real scores lie in [−k, k] and 0 is itself an entry, so no adjacent gap straddles 0. Two breaks on one side need 2B = 2k − 2D > k ⟺ k > 2D. Reversal negates scores and preserves μ. |
| 93–98 | ℓ ≤ D, h ≤ D; a, b ≤ 2D+1; m ≥ 1 | PROVED | The middle block contains the dummy 0, so its minimum is ≤ 0. Hence a low ≤ (that minimum) − B ≤ −B, giving ℓ ≤ D. Internal arcs give a(a−1)/2 ≤ aD. m ≥ 2(k − 2D) − 1 ≥ 1. |
| 106 one break | all 0 ≤ j ≤ a feasible; a = 2s+1; index s positive, s+1 negative | PROVED | k+1−j ≤ 2k+2−a. If a is even, a/2 is self-complementary. Swapping a selected nonlow for a spare low strictly decreases the sum, because lows < every nonlow (gap ≥ B > 0) and the dummy is a nonlow. A negative layer s cannot pass to a positive layer s+1 by a strict decrease. |
| 110–115 | ℓ − D ≤ z ≤ D − h; the connector change ℓ − h − z ∈ [ℓ−D, D−h] ⊂ [−D, D], and D < B | PROVED | Re-expanded; also in the connector cone (6 steps, re-run). |
| 117–121 | profiles (s+q, k+1−s−2q, q); the feasible q form an interval; nonempty at q = ⌊b/2⌋ | PROVED | s+b ≤ a. ε = 0: m = 2k+1−2b−2s is odd, and the count is (m+1)/2 + (b mod 2) ≤ m+1 ⟺ m ≥ 1. ε = 1: m = 2(k−b−s) is even and ≥ 1, hence ≥ 2, and the count is m/2 + 1 + (b mod 2) ≤ m+1. |
| 123 | q → q+1 connection; ε = 1; exchange into the opposite layer | PROVED | If q+1 is feasible, the middle count at q is ≥ 2, and there is a spare low (s+q+1 ≤ a) and a spare high (q+1 ≤ b). By within-block connectivity the selected pair can be the dummy plus one real middle; it is replaced by one low and one high, with \|Δ\| ≤ D < B and the index unchanged. If ε = 0, complementation fixes index s, a contradiction. a − s − ⌊b/2⌋ = s+1+⌈b/2⌉ ≥ 1 spare low, so a middle-to-low exchange strictly decreases the sum into layer s+1, which is uniform by the complement bijection. |
| 127–130 (3) | a = b+2s+1, m = 2(k−s−b); bounds for real k- and (k+1)-sets | PROVED | |
| 134–140 (4) | s + b/2 ≤ l ≤ D; b ≤ 2(l−s); p ≥ y ≥ k − 4l + 3s ≥ 4δ + 1 | PROVED | y = k−s−2b ≥ k−s−4(l−s), and k ≥ 4D+1 gives k − 4l + 3s ≥ 4δ + 1 + 3s. So 0 ≤ y ≤ p ≤ m and p ≥ m/2. |
| 142–148 (5) | averaged sign bounds; p(V−U) ≤ δ | PROVED | The q = 0 profiles (s lows + p middles, size k, index s) and (s+1 lows + p middles, size k+1, index s+1) are feasible: s+1 ≤ a and p ≤ m. Averaging over low subsets is valid. The sum is k − l − p(V−U) ≥ 2ν = k − D. |
| 152–160 | 4p(U−s)+3p ≥ 5k−2D−4s(l−s)−3s = 5k−2D−(D+1)²+(D+1−2s)²+4s(D−l)+s; 4p(s−V)+3p ≥ 4(s+1)(l−s)+k−2D+s | PROVED | Both expanded by hand with p = k−s and 4ν = 2k−2D, and checked in SymPy (cone steps `bottom`, `top`). |
| 162 | integrality gives U ≤ s ≤ V | PROVED | If U > s, max(first p) ≥ s+1, so all of the last y are ≥ s+1. Since m = p+y and y ≤ p, the top p are positions y+1..m: the largest p−y of the first p (sum ≥ (p−y)U) plus the last y. Hence p(V−U) ≥ y(s+1−U) ≥ y/4 > δ. The case V < s is symmetric. Nothing breaks when p > m/2. |
| 164–174 | final sets; s, t > 0; D ≥ j + \|k−j−2st\| ≥ C−1 | PROVED | Sizes k and k+1, profiles q = 0 at index s and s+1 (no highs). s(j−k) + ps = st and (s+1)(k−j) − ps = k−j−st. ν ≥ 1 gives st > 0. 2ν = k−D then gives D ≥ max(k−2st, 2j+2st−k). With j = s+t, n − (2s+1)(2t+1) = 2(k−j−2st), and the midpoint is j+1. |
| 182–186 balancing lemma | the t-smallest sum is ≤ f(r,A,t), attained at once by the balanced list | PROVED | The Robin Hood transfer cannot lower the minimum t-sum. Subsets containing only the larger entry were ≥ old min + 2, so they are ≥ old min + 1 after the transfer. The sum of squares falls by 2(X−Y) − 2 ≥ 2. A brute-force check (all lists, r ≤ 5) gives 0 mismatches. |
| 188 | group minima are independent; highs via indegrees or negation | PROVED | For a fixed profile, min = Σ over groups of the smallest c_i entries. I bounded highs directly on the centred list (k − h) instead of through f(b, H0, b−q) − H0 + qk; the counts agree. |
| 192–201 | the enumerated ranges are necessary; the Z formula; a strict exclusion contradicts (3) | PROVED | a ≥ 1 and b < a with a − b odd follow from (3); a ≤ 2D+1 from 98. The L0 and H0 ranges come from internal arcs and ℓ, h ≤ D. M0 = (a−b)k − L0 + H0 from Σz = 0. (q, i) is feasible ⟺ 0 ≤ q ≤ b and 0 ≤ t ≤ m. Only index-s positivity is used, which is valid. Equality is correctly not counted as an exclusion. Residual orders satisfy k > 2D, so (3) applies. |
| 205–215 | counts 324 / 1,225 / 3,721 / 1,225 / 3,721 / 9,604 / 87,025 = 106,845 | PROVED | Reproduced by my own code (below). The B values equal (k² + C − 1)/2. |
| 219 | Landau sufficiency proof | PROVED | The standard discrepancy and reachable-set argument; the steps are correct. |
| 221–227 | enumeration, pruning, 128-bit width, 64-bit counts | PROVED | Audited below. μ ≤ ⌊k/2⌋ by the gap lemma with ν = μ, so the needed bits are ≤ k² + ⌊k/2⌋ = 126. |

#### Independent tests (`referee/referee2/`, `referee/referee2/logs/`)

- `exact_par.cpp` is my own OpenMP enumeration of every Landau sequence, with no μ pruning, and exact μ by bitset subset-sum (`referee/referee2/logs/exact_par.log`).
  - n = 21: 915,695,102 sequences, max μ = 3, B = 52, MATCH.
  - n = 23: **11,605,141,649** sequences, max μ = 3, B = 63, MATCH (769 s).
  - n ≤ 19 was done earlier (cuts_add referee log) and also matches.
- `ranges.cpp` covers (2), k > 4D, and the residual set for all odd n in [23, 10⁶]: exactly the seven listed orders, with no failure of (2).
- `residual_mine.py` is an independent re-implementation of the exhaustion (no packet code): Python divmod-balanced lists, all (q, i) tried, and highs on the centred list. Tuple counts and exclusions are exactly 324, 1225, 3721, 1225, 3721, 9604, 87025 (106,845 in total), with 0 survivors. The balancing bound brute-force check gives 0 mismatches.
- `residual_control.py` is a negative control showing the exhaustion is not vacuous. Re-running it with D′ = C − 1, a value actually attained (and k > 2D′ holds), leaves survivors at every residual order: 24, 30, 110, 25, 32, 98, 257. The summary (a, 0, a(s+t), 0) of every explicit minimizing construction is among them. With D = C − 3 there are 0 survivors.
- `lemma_test.py` is an adversarial test of the gap/sign lemmas and the order-statistic chain.
  - Why it applies: the lemmas use only "all (k+1)-choices have \|sum\| ≥ ν, B = 2ν = k − D > D". So every real tournament with k > 2d satisfies them with D := d, ν := μ, and each such state is a non-vacuous instance.
  - For each Landau-valid state with k > 2d (exact μ), I checked the break count, ℓ, h ≤ d, a − b odd, a, b ≤ 2d+1, and m = 2(k−s−b).
  - I also checked the exact min and max over every feasible profile of layers s and s+1 at both real sizes (≥ μ and ≤ −μ). When k > 4d and (2) hold, I checked (4), (5), the U and V brackets, U ≤ s ≤ V, s, t > 0, and the final inequality.
  - Starts: minimizing and near-minimizing constructions, two-sided synthetic sequences, and constructions padded with b dominated and b dominating vertices (to force two breaks). These were hill-climbed by unit transfers on odd 23 ≤ n ≤ 201 (all residual orders included).
  - Totals: **16,718 applicable states (14,431 one-break, 2,287 two-break, 1,006 with the full k > 4d chain), 0 failures** (`referee/referee2/logs/SUMMARY_lemma.txt`).
  - In batch 2, the histogram of d − (C−1) over the checked states is {0: 27, 2: 471, 4: 831, 6: 708, 8: 437, 10: 280}, so the test reaches extremal states. Batch 1 ran an earlier version of the script that had no histogram counter.
- `sym_check2.py` replays every cone.json certificate against goals I restated from NOTE.md (not imported from check.py), under my own SymPy cone evaluator: below 10, above 10, ranges 3, connector 6, inverse 16. All OK.

#### Audit

- `CHECK.sh`. Integrity runs first. Both programs are compiled at -O2 and at -O3 -DNDEBUG, and the outputs are compared with `cmp` against the shipped files (scores.txt and the seven order files). Residual output goes to mktemp, with exactly 7 files. check.py, replay.py and tamper.py transcripts are compared in both modes and across modes. No `assert` is used.
- `scores.cpp`. The memo state (p, prev, sum) suffices. lo = max(prev, C(p+1,2) − sum); hi = min(n−1, ⌊(nk − sum)/(n−p)⌋).
  - Pruning is sound for the maximum: a k-subset of a prefix is a k-subset of the full list, so μ ≤ best.
  - There is no formula seed (best = −1). Unpruned leaves exit with code 21 if no k-sum lies within ⌊k/2⌋, and `target` exits with code 24 if best > k/2, so the 2μ ≤ k claim is enforced, not assumed.
  - reach rows j > p+1 stay zero; truncation above bit 127 is harmless. The program checks seen + pruned = count.
  - My over-pruning tamper (`target(best+1)`) makes it exit 24 with different output.
- `residual.cpp`. `least` uses floor division with a sign fix; it takes the first successful (q, i) and exits 34 on any survivor. My `<=` tamper changes all seven order files.
- `replay.py`. It recomputes C by (H, u). It enumerates (b, s, excess) independently, checks coverage with no duplicates or extras, builds explicit balanced centred lists, and re-verifies z and strictness. Its scores check does a reverse Landau count and a witness subset-sum check. It verifies witnesses only, not the optimum; the optimum comes from the C++ enumeration, as NOTE:227 says, and is independently confirmed by my exact_par.
- `tamper.py`. 36 distinct codes from real subprocesses on copytree'd packets, each requiring an exact return code and stderr. The mathematical mutations bypass the manifest. The loop lambda at :98 is called immediately, so it binds correctly.
- My 12 own tampers were all rejected (`referee/referee2/logs/own_tamper.log`):

| Tamper | Rejection |
|---|---|
| order-71 z | rc 52 |
| order-41 q = b+1 | rc 51 |
| order-31 row deleted | rc 50 |
| order-29 header | rc 48 |
| residual list without 71 | rc 56 |
| scores μ(23) | rc 41 |
| scores count(21) | rc 45 |
| square term dropped from `bottom` | rc 10 |
| `ranges.size` constant | rc 10 |
| problem.json list | rc 11 |
| residual.cpp `<=` | outputs differ |
| scores.cpp over-pruning | rc 24, outputs differ |

- What is certified, as VERIFICATION.md:7–15 says correctly:
  - mechanically: the polynomial steps, the finite ranges, the exclusions and the enumeration;
  - in prose only: the graph and sorted-list arguments (the gap lemma, connectivity, the integrality implication used as branch input, and the balancing lemma).

#### Findings

All are P3 and optional, with no effect on correctness.

- P3-1, NOTE:93: "since its score is at most \\(-B\\)" leaves implicit why. Suggested text: "since the block above the lower break contains the dummy zero, so its least entry is at most 0 and every low score is at most \\(-B\\)".
- P3-2, NOTE:197: the letter \\(t\\) for the middle count clashes with \\(t=j-s\\) at NOTE:164. Suggested: rename it to \\(c\\) in "\\(c=k+i-s-2q\\) middles … \\(0\\le c\\le m\\)" and in "\\(f(m,M_0,c)\\)" on line 199.
- P3-3, NOTE:83: "Since \\(D\\ge w-3\\ge0\\), substituting the upper bound for \\(D\\)" would be clearer as "Both expressions decrease in \\(D\\ge0\\), and \\(D\\ge w-3\\ge0\\); substituting the upper bound for \\(D\\) …".

I found no wrong line numbers among those checked: main.tex 614, 673, 830–996, 1161; NOTE internal references.

## Referee 3 report (Opus family, blind)

### Third referee report: CUTS_EXACT_ALL_v1 (B(n) for all odd n)

Referee: third, independent (Opus family). I did not read the reports of the other referees or the review files of the addendum (item 190).
Packet: version 1 (archive sha256 `9d9b8dbf8786ca8ef41b1d990e5a9a90cd11fcf9013088f56943ad2797868ef0`, matches; the extracted archive is byte-identical to the packet). Source: `main.tex` of arXiv:2612.18070v1 (sha256 `ac2db0b9…`, matches SOURCE_READING). I worked in copies and wrote nothing inside the packet.

Claim: for every odd n = 2k+1 ≥ 3, B(n) = (k² + C(n) − 1)/2, where C(n) = min over odd x, y ≥ 1 of (x + y + |n − xy|)/2.

#### Verdict

**PASS** (class FULL). I found no P1 or P2 issues. The P3 items below are optional clarity or reproducibility fixes. I re-derived every step of the proof by hand and checked every finite part with my own programs.

#### (1) Reduction: PROVED

The packet's reduction is NOTE.md 30–40. Take a bisection with |X| = k and |Y| = k+1, and let S(X) = Σ_{v∈X}(d⁺(v) − k).

- Then Σ_X (d⁺ − d⁻) = e(X,Y) − e(Y,X), because arcs inside X cancel.
- Also d⁺ − d⁻ = 2d⁺ − 2k, so that sum equals 2S(X).
- With e(X,Y) + e(Y,X) = k(k+1), this gives min = k(k+1)/2 − |S(X)|.
- Hence B(T) = k(k+1)/2 − μ = (k² + d)/2 with d = k − 2μ.

`brute_tournaments.cpp/.log` checks every labelled tournament on n = 3, 5, 7 (2,097,152 in total). It finds B = 1, 3, 6 and 0 disagreements with the reduction formula. B depends only on the score sequence.

#### (2) Upper bound (construction, NOTE.md 41–59): PROVED

I re-derived all out-degrees for both signs σ = ±1, with n = ab + 2σe. The vertex classes are W, X_R (selected / unselected) and the middle part. I also re-derived the score formula, giving d = s + t + e = C − 1 at a minimizer.

Edge cases:

- e ≤ st when σ = −1 (NOTE 49): this follows from comparing with the pair (1, n), whose cost is k+1. So σ = −1 forces s, t ≥ 1, and s = 0 or t = 0 only arises with σ = +1.
- λ ≥ e holds in both signs.
- λ = 0 gives the regular tournament.
- e = 0 is covered.

`construction_check.py/.log` builds explicit adjacency matrices for all 294 minimizing pairs (a, b, σ) with n = 3..201. For each it checks that the matrix is a tournament, that the scores match, and computes μ exactly. There are 0 failures, and d = C − 1 for every order. `construction_wide.py/.log` covers 7,283 pairs (every valid pair, not just minimizers, for n ≤ 121) and gets d = s+t+e with 0 failures.

#### (3) Lower bound, line by line

| Step | NOTE.md lines | Status | Note |
|---|---|---|---|
| Parity of d and C−1 | 67–71 | PROVED | d ≡ k (mod 2); C−1 has the same parity (checked with scan4D for n ≤ 10⁶) |
| Facts (2), analytic part n ≥ 121 | 79–83 | PROVED | Re-derived (9r²+88r+4)/100, r²/2+5.8r+1.8 and (81r²+1262r+3731)/100; u < w needs w > 4, which holds |
| Facts (2), finite part 23 ≤ n < 121 | 79–83 | PROVED | Own scan4D.cpp, 0 failures (it scans the full range to 10⁶) |
| C ≥ √n and the −3/8 + (C−w)/2 correction | ~20, 75–78 | PROVED | |
| Dummy-zero / gap lemma | 87–91 | PROVED | Gaps cannot straddle 0; two breaks on one side need 2B ≤ k, which contradicts k > 2D |
| a, b ≤ 2D+1; m ≥ 1 | 93–98 | PROVED | |
| One-break sign lemma | 104–106 | PROVED | |
| Two-break sign lemma incl. truncated profiles | 108–123 | PROVED | The change ℓ−h−z lies in [ℓ−D, D−h], so \|change\| ≤ D < B. The feasible q form an interval that contains ⌊b/2⌋. The middle-count formula (m+ε+1)/2 + (b mod 2) is checked. The q → q+1 link uses a spare low/high vertex. ε = 0 leads to a contradiction. The exchange at ⌊b/2⌋ uses a − s − q ≥ s+1 |
| Conclusion (3) | 125–127 | PROVED | |
| Order statistics k > 4D: sets U, V, (4), (5) p(V−U) ≤ δ | 134–150 | PROVED | Both displayed inequalities re-derived exactly |
| Integrality steps | 150–160 | PROVED | |
| Final two sets: ν ≤ st and ν ≤ k−j−st | 160–168 | PROVED | |
| Positivity s, t ≥ 1 | 168–170 | PROVED | Follows from st > 0 |
| Final contradiction | 170–174 | PROVED | D ≥ j + \|k−j−2st\| equals (cost of the pair) − 1 ≥ C−1, contradicting D = C−3 |
| Balancing lemma | 180–188 | PROVED | Correct. A shorter direct proof exists (P3-1) |
| Residual conditions, necessity | 190–215 | PROVED | The Z formula re-derived. The conditions are complete: a ≥ b by reversal symmetry and a−b odd by (3) |
| Landau's criterion as used | 219 | PROVED | Only sufficiency is used, and the proof given is correct |

#### (4) Own programs

All of these are in this folder; none reuse packet code.

| Check | Program / log | Result |
|---|---|---|
| Exact B(n), odd n = 3..21, by enumerating every Landau score sequence (with a sound μ-pruning bound) | `exact_small.cpp`, `exact_small.log` | All MATCH the formula. Sequence counts equal OEIS A000571 (n=21: 915,695,102 sequences, 304 s) |
| Exact n = 23 | `exact_23.log` | MATCH: 11,605,141,649 sequences, max μ = 3, B(23) = 63 |
| Facts (2) and the k ≤ 4D list up to 10⁶ | `scan4D.cpp`, `scan4D.log` | Fast C agrees with brute-force C for n ≤ 3001. Facts (2) have 0 failures over 499,989 odd orders. The k ≤ 4D orders are exactly 23 29 31 33 39 41 71 |
| Residual exhaustion, re-implemented from my own derivation (I proved the t-smallest-sum bound max(t·v, A−(r−t)(v+1)) independently) | `params_residual.py/.log` | Tuple counts are 324 / 1,225 / 3,721 / 1,225 / 3,721 / 9,604 / 87,025 for the seven orders, matching the claim. Every tuple is excluded |
| Negative control for the exhaustion | `residual_negcontrol.py/.log` | At D' = C−1, i.e. the true value, tuples stay unexcluded at n = 23, 29, 31 (24, 30 and 110 of them), including the construction's own summary (3,0,12,0) at n=23. So the test is not vacuously strong |
| Counterexample search, mode 1: exhaustive over balanced group summaries, n = 23..61 | `search_counter.cpp`, `search_S1.log` | 196,599 evaluations, 0 Landau-valid sequences with d < C−1 |
| Counterexample search, mode 2: construction-seeded plateau local search, n = 23..401 | `search_S2.log` | 190 of 190 odd orders, 188,146 evaluations, 0 counterexamples. The predicted max μ = (k−C+1)/2 is attained at every order |

#### (5) Packet code audit

`CHECK.sh` replays cleanly on a copy: exit 0, `CUTS EXACT ALL FINAL PASS`, 36 tamper codes, 1 m 50 s (`check_replay.log`).

- `residual.cpp`: `least` floors correctly for negative quotients. It enumerates a ≤ 2D+1 and b < a with a−b odd, with L and H over their full ranges. It uses the strict test 2z < k−D, and exits 36 unless exactly 7 residual orders are found.
- `replay.py`: cost(n) is computed independently (by midpoints). Balanced lists come from floor differences. The coverage loop over (b, s) checks the counts exactly (pop / no-extra).
- `scores.cpp`: uses a 128-bit reach table, with target bits ≤ 126. Pruning charges memoized path counts, and it checks seen + pruned = total.
- `check.py`, `kernel.py`, `cone.json`: algebraic certificates only, so they are supplementary.
- `integrity.py`: covers 26 files with 10 independent pins.
- No checker depends on Python `assert` (asserts would be stripped under `-O`).

`mutate_forged.py/.log` (usage: `mutate_forged.py <packet> <work>`, exit 0 only if every mutation is rejected) tests my own mutations. Each one also forged SHA256SUMS, the pin in integrity.py, and integrity.py's own digest, so integrity reported PASS every time and the maths layer had to catch the change.

- `residual.cpp` with a non-strict `2*z<=k-D`: rejected, because the regenerated order-23.txt differs.
- The last row of order-71.txt with z 11→10: rejected, because the regenerated file differs at line 87026.
- `scores.cpp` over-pruning with `target(best+1)`: rejected with exit 24, "crossing bound failure".
- `replay.py` formula off by one: rejected with exit 46, "small-order formula mismatch".

#### n = 23 status

The run (`exact_small 23 23`) started about 21:56Z and finished during report finalization. It enumerated 11,605,141,649 Landau score sequences, with max μ = 3 (the witness was rechecked), giving d = 5, C = 6 and B(23) = 63, matching the formula (1,171.8 s; `exact_23.log`). The sequence count continues the A000571 values matched for n ≤ 21; I did not look up the n = 23 term again. The verdict does not depend on this run, because order 23 is already covered by the residual exhaustion that I re-implemented (`params_residual.py/.log`).

#### Findings

No P1 or P2 findings.

- P3-1 (NOTE.md:180–188). The balancing lemma is correct but long. A direct case split on x_t ≤ v versus x_t ≥ v+1 gives the bound max(t·v, A−(r−t)(v+1)) in a few lines.
- P3-2 (NOTE.md:49). "[v1, lines 830–996](https://arxiv.org/html/2612.18070v1)" refers to line numbers in the TeX source. On the arXiv HTML page those numbers don't exist. Say "main.tex lines".
- P3-3 (NOTE.md:49, 41–59). The σ = −1 (product above n) construction is the packet's own work, not the source's (SOURCE_READING.md:19 says this correctly). It is correct; I verified it by hand and with explicit matrices. It deserves to be marked more prominently as new.
- P3-4 (CHECK.sh:10–28). The toolchain is unpinned (`python3`, `g++ -std=c++17` taken from PATH). Recording the versions in the replay output would help reproduction.
- P3-5 (VERIFICATION.md). Say explicitly that check.py/kernel.py/cone.json are supplementary, and that the proof does not depend on them.

#### What I could not check

- There is no Lean or other formal proof. The analytic part (n ≥ 121) and the prose lemmas were checked by hand re-derivation only.
- For n > 61, my counterexample search is heuristic (local search). For n ≥ 23 the lower bound rests on the proof, which I checked by hand, not on exhaustive search. An earlier purely random local search of mine was too weak to even reach the optimum, so I don't count it as evidence.
- I did not read the other referees' reports.

## Novelty gate report (Gemini family)

Novelty gate delta for the exact all-odd-\(n\) tournament bisection formula derived from [arXiv:2612.18070v1](https://arxiv.org/abs/2612.18070) (Kawarabayashi, Picasarri-Arrieta, Zu, "Maximum cuts of tournaments", submitted 2026-12-11, announced 2026-12-14).

#### Verdict Summary

Target claim (all odd \(n = 2k+1 \ge 3\)): the minimum over all tournaments \(T\) of order \(n\) of the maximum bisection value \(\mathscr{B}(T) = \max_{|X|=k} \min\{e_T(X, V\setminus X), e_T(V\setminus X, X)\}\) equals
\[\mathscr{B}(n) = \frac{k^2 + C(n) - 1}{2}, \qquad C(n) = \min_{\substack{x, y > 0 \\ x, y \text{ odd}}} \frac{x + y + |n - xy|}{2}.\]
For odd \(n = 3, 5, \dots, 23\), this yields \(\mathscr{B}(n) = 1, 3, 6, 9, 14, 20, 26, 34, 43, 52, 63\) and \(C(n) = 2, 3, 4, 3, 5, 6, 4, 6, 7, 5, 6\).

Verdict: **UNTOUCHED** as of 2026-12-14 21:52 UTC (status read in the primary sources and verified across all 20 binding channels below).

This stronger claim strictly implies both weaker results gated earlier on 2026-12-14 (the exact formula for odd \(n \ge 4901\), and the unboundedness of the excess in Problem 1.6 of [arXiv:2612.18070v1](https://arxiv.org/abs/2612.18070), READ). No exact formula for \(\mathscr{B}(n)\) for odd \(n\) appears in [arXiv:2612.18070v1](https://arxiv.org/abs/2612.18070), its 27 cited references, the broader digraph-bisection or tournament-discrepancy literature, indexed OEIS entries, or any of the 20 monitored channels.

#### Primary Source Status

The source preprint [arXiv:2612.18070v1](https://arxiv.org/abs/2612.18070) (READ, live check 2026-12-14 21:52 UTC) remains at version v1, submitted Fri, 11 Dec 2026 07:09:34 UTC and announced Monday, 14 Dec 2026. No v2 revision or follow-up preprint exists on arXiv. Status: read in the primary source.

What [arXiv:2612.18070v1](https://arxiv.org/html/2612.18070v1) (READ, TeX source also inspected) proves and leaves open:

- Theorem 1.1 proves \(\mathscr{P}(T) \ge \mathscr{B}(T) \ge \frac{1}{8}n^2 - \frac{1}{4}n\) for every tournament \(T\) of order \(n\), and Proposition 3.1 shows equality for every even \(n\). Status: read in the primary source.
- Theorems 1.2 and 1.3 bracket odd \(n\) by \(\frac{1}{8}n^2 - \frac{1}{4}n + \frac{1}{2}\sqrt{n} - 3 \le \mathscr{B}(n) \le \frac{1}{8}n^2 - \frac{1}{4}n + \frac{1}{2}\sqrt{n} + 2n^{1/4} + \frac{9}{4}\), with \(\mathscr{B}(n) \le \frac{1}{8}n^2 - \frac{1}{4}n + \frac{1}{2}\sqrt{n} - \frac{3}{8}\) for infinitely many odd \(n\). Status: read in the primary source.
- Problem 1.6 asks to show \(\limsup_{n \to \infty} (\mathscr{B}(n) - (\frac{1}{8}n^2 - \frac{1}{4}n + \frac{1}{2}\sqrt{n})) = +\infty\), and remarks that the authors expect \(\Omega(n^{1/4})\) excess for infinitely many odd \(n\). They explicitly state in Section 1.3 that they are unaware of prior Edwards-type bounds for tournaments and give no exact formula for odd \(n\). Status: read in the primary source.
- Author homepages checked at 21:45 UTC: [Lucas Picasarri-Arrieta](https://lucaspicasarri.github.io/) (READ, lists [arXiv:2612.18070](https://arxiv.org/abs/2612.18070) with no follow-up) and [Kawarabayashi Lab](https://kklab.nii.ac.jp/) (READ, no follow-up listed); no personal homepage for Chunlei Zu was found (NOT READ). Status: read in the primary source.

#### Literature Audit

Every requested paper family and all 27 bibliography keys actually cited in [arXiv:2612.18070v1](https://arxiv.org/html/2612.18070v1) were checked.

References cited inside [arXiv:2612.18070v1](https://arxiv.org/html/2612.18070v1) (27 unique keys in the TeX source, READ):

- Undirected Max-Cut and judicious partitions: Edwards (1973, 1975), Erdős (1995), Alon (1996), Bollobás and Scott (1999, 2002 Contemp. Comb., 2002 RSA), Scott (2005), Xu and Yu (2011), Lee, Loh, and Sudakov (2013), Xu (2016). None studies balanced two-directional cuts of tournaments; Bollobás and Scott (2002, Section 9) covers only one-directional cuts \(e_T(X,Y) \ge \frac{1}{8}n^2 - \frac{1}{8}\) (odd \(n\)) or \(\frac{1}{8}n^2 + \frac{1}{4}n\) (even \(n\)). Status: read in the primary source (`arXiv:2612.18070v1` Section 1.3 and `arXiv:1109.3180v4`).
- Directed judicious partitions and bisections: Lee, Loh, and Sudakov (2016), Hou, Wu, and Yan (2017), Hou and Wu (2018), Hou, Li, and Wu (2020), Hou, Ma, Yu, and Zhang (2020), Liu and Yu (2021), Wu and Hou (2022), Liu, Ma, and Zu (2024), Ma, Wu, and Zeng (2026), Folz and Tyomkyn (2026), and Ma, Wang, Zeng, and Zu (unpublished manuscript). All prove bounds in terms of \(m\) and minimum out-degree or semidegree \(\delta\); the strongest consequence cited in `2612.18070v1` for tournaments is \(\mathscr{B}(T) \ge \frac{1}{8}n^2 - \frac{5}{8}n\) from Theorem 1.4 of the unpublished Ma–Wang–Zeng–Zu manuscript (strictly weaker than \(\frac{1}{8}n^2 - \frac{1}{4}n\)). Status: read in the primary sources listed below.
- Tournament background: Moon (1968), Alon, Pach, and Solymosi (2001), Bang-Jensen and Gutin (2009, 2018), Nguyen, Scott, and Seymour (2025). Cited only for basic tournament degree properties (Propositions 2.2.1–2.2.2 of Bang-Jensen and Gutin 2018) and general structure, with no bisection formula. Status: read in the primary source (`arXiv:2612.18070v1`).

Primary-source checks on each requested literature family:

- Alon, Bollobás, Gyárfás, Lehel, and Scott (2007), "Maximum directed cuts in acyclic digraphs", J. Graph Theory 55, 1–13 ([author PDF](https://web.math.princeton.edu/~nalon/PDFS/abgls4.pdf), READ). Studies the one-directional maximum directed cut \(g(m)\) and acyclic \(h(m)\) (\(\Theta(m^{3/5})\) to \(O(m^{4/5})\)), degree-restricted classes \(\mathcal{D}(k,l)\), and cut coverings. Notes that regular odd tournaments attain the one-directional Edwards-type bound \(g(\binom{2t+1}{2}) = t(t+1)/2\), with no two-directional or balanced bisection formula for tournaments. Status: read in the primary source.
- Ai, Gerke, Gutin, Yeo, and Zhou (2024), "Bounds on Maximum Weight Directed Cut" ([arXiv:2304.10202v1](https://arxiv.org/html/2304.10202v1), READ). Studies one-directional maximum weight directed cut \(\mathrm{mac}(D)\); regular tournaments appear only as sharpness examples for one-directional bounds. Status: read in the primary source.
- Gerke, Gutin, Yeo, and Zhou (2024), "Lower Bounds for Maximum Weight Bisections of Graphs with Bounded Degrees" ([arXiv:2401.10074v1](https://arxiv.org/html/2401.10074v1), READ). Studies undirected weighted bounded-degree graphs, not tournaments. Status: read in the primary source.
- Lee, Loh, and Sudakov (2013), "Bisections of graphs", J. Comb. Theory B 103(5), 599–629 ([arXiv:1109.3180v4](https://arxiv.org/html/1109.3180v4), READ). Proves undirected bisection extensions of Edwards's bound via tight components and judicious bisections under minimum degree \(\delta\). No tournament bisection formula. Status: read in the primary source.
- Lee, Loh, and Sudakov (2016), "Judicious partitions of directed graphs", RSA 48(1), 147–170 ([arXiv:1305.2986v2](https://arxiv.org/html/1305.2986v2), READ). Proves unrestricted directed bipartition bounds under \(\delta^+ \ge d\) for \(d = 2, 3\) and poses the general conjecture for all \(d\). No tournament bisection formula. Status: read in the primary source.
- Hou, Wu, and Yan (2017), "On bisections of directed graphs", Eur. J. Comb. 63, 44–58 ([ScienceDirect page](https://www.sciencedirect.com/science/article/pii/S0195669817300112), full PDF NOT READ due to paywall; main theorem verified via [arXiv:2612.18070v1](https://arxiv.org/html/2612.18070v1) Section 1.2 and citation snippet on [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0012365X10001081)). Proves \((\frac{\delta}{4(\delta+1)} - o(1))m\) for even \(\delta^+ \ge 2\) and \((1/4 - o(1))m\) for \(C_4\)-free underlying graphs; no exact formula for tournaments. Status: from secondary citations in primary source `arXiv:2612.18070v1`.
- Hou and Wu (2018), "Bipartitions of oriented graphs", J. Comb. Theory B 132, 107–133 ([DOI](https://doi.org/10.1016/j.jctb.2018.03.003), full PDF NOT READ due to paywall; main theorem verified via [arXiv:2608.24095v1](https://arxiv.org/html/2608.24095v1) and [Taylor & Francis survey abstract](https://www.tandfonline.com/doi/abs/10.1080/09728600.2022.2148589)). Proves \((\frac{d}{2(2d+1)} - o(1))m\) for oriented graphs with minimum semidegree \(d \ge 21\); no exact tournament bisection formula. Status: from secondary citations in primary source `arXiv:2608.24095v1`.
- Hou, Ma, Yu, and Zhang (2020), "A bound on judicious bipartitions of directed graphs" ([arXiv:1805.05506v1](https://arxiv.org/html/1805.05506v1), READ). Proves \((\frac{d-1}{2(2d-1)} - o(1))m\) for \(\delta^0 \ge d \ge 2\); no tournament bisection formula. Status: read in the primary source.
- Liu, Ma, and Zu (2024), "Optimal bisections of directed graphs", RSA 64, 138–153 ([arXiv:2302.04050v1](https://arxiv.org/html/2302.04050v1), READ). Proves \((\frac{d}{2(2d+1)} - o(1))m\) for bisections under \(\delta^0 \ge d\); no exact tournament formula. Status: read in the primary source.
- Ma, Wu, and Zeng (2026), "Sharp Bisection Bounds for Digraphs" ([arXiv:2608.24095v1](https://arxiv.org/html/2608.24095v1), READ). Removes the \(o(1)\) error term to give \(\frac{d(m+d+1)}{2(2d+1)}\) for large \(m\), and proves a universal digraph bisection lower bound \((m-n+1)/4\) (Theorem 1.3), which on tournaments gives only \(\frac{1}{8}n^2 - \frac{3}{8}n + \frac{1}{4}\). Status: read in the primary source.
- Folz and Tyomkyn (2026), "Optimally large cuts in both directions" ([arXiv:2610.21381v1](https://arxiv.org/html/2610.21381v1), READ). Resolves Scott's question and the Lee–Loh–Sudakov conjecture for unrestricted bipartitions under \(\delta^+ \ge d\); does not derive \(\mathscr{B}(n)\) for tournaments. Status: read in the primary source.
- Erdős–Spencer / Spencer tournament ranking discrepancy and doubly regular / Hadamard tournaments: checked via Yang and Zeng (2026), "Intersections of Tournaments" ([arXiv:2608.27965v1](https://arxiv.org/html/2608.27965v1), READ, summarizing Erdős–Spencer 1971/72, Spencer 1971/72 and 1980, and Bollobás–Scott 2015) and Satake (2019), "A constructive solution to a problem of ranking tournaments" ([arXiv:1902.10204](https://arxiv.org/abs/1902.10204), ABSTRACT READ). Ranking discrepancy measures agreement with linear orderings \(\mathrm{TT}_n\) and scales as \(\Theta(n^{3/2})\), where doubly regular and Paley/skew-Hadamard tournaments are extremal. By contrast, a tournament's bisection discrepancy depends solely on its score sequence via \(e_T(X, V\setminus X) - e_T(V\setminus X, X) = 2\sum_{x \in X}(d^+(x) - k)\) for \(|X|=k\) (so regular tournaments have zero bisection discrepancy and maximal \(\mathscr{B}(T) = \binom{k+1}{2}\)), making the two extremal problems structurally distinct. Status: read in the primary source (`arXiv:2608.27965v1`, `arXiv:2612.18070v1`).
- Score-sequence cut and imbalance literature: Ghosh, Kuchlous, Mehra, and Mukhopadhyay (ESA 2026, [arXiv:2607.15260v1](https://arxiv.org/html/2607.15260v1), READ) study cycle-reversal invariance of cut profiles determined by the score sequence from an algorithmic standpoint without studying extremal \(\mathscr{B}(n)\); Khan (2014, [arXiv:1402.2456v1](https://arxiv.org/html/1402.2456v1), READ) characterizes realizable imbalance sets; Gyárfás and Lehel, "2-Partition-Transitive Tournaments" ([author PDF](https://www.renyi.hu/~gyarfas/Cikkek/85_2partitiontranstourn.pdf), SNIPPET READ) studies realizing score sequences with transitive halves. None addresses \(\mathscr{B}(n)\) or \(C(n)\). Status: read in the primary source.
- OEIS sequence check: indexed web searches restricted to `oeis.org` for `1 3 6 9 14 20 26 34 43 52`, `1 3 6 9 14 20 26 34 43 52 63`, `2 3 4 3 5 6 4 6 7 5 6`, and tournament bisection/cut keywords returned 0 matching sequences. Direct `oeis.org` endpoints could not be opened (see below). Status: from indexed search only (direct OEIS NOT READ).
- Same-day arXiv digest check: [Post-Cutoff 2026-12-14 Hexagon arXiv listing](https://postcutoff.com/e/2026-12-14-hexagon-arxiv-results-december-14-listing/) (READ) lists `2612.18070` only as an arXiv announcement with no claimed solution. Status: from a tracker.

#### What Could Not Be Opened

- Hou, Wu, and Yan (2017) full text at [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0195669817300112) (NOT READ; publisher paywall). Main result verified from [arXiv:2612.18070v1](https://arxiv.org/html/2612.18070v1) and indexed abstract snippet.
- Hou and Wu (2018) full text at [DOI 10.1016/j.jctb.2018.03.003](https://doi.org/10.1016/j.jctb.2018.03.003) (NOT READ; publisher paywall). Main result verified from [arXiv:2608.24095v1](https://arxiv.org/html/2608.24095v1) and survey abstract.
- Ma, Wang, Zeng, and Zu, "Judicious Bipartitions of Directed Graphs via Optimization" (cited as an unpublished manuscript in `arXiv:2612.18070v1`; NOT READ; no public preprint URL exists).
- Direct OEIS search endpoints (`https://oeis.org/search` and `https://oeis.org/names.gz`) returned Cloudflare HTTP 403 (`cf-mitigated: challenge`) via direct HTTP and robots.txt disallow via fetcher (NOT READ directly; covered via indexed `oeis.org` web searches returning 0 matches).
- Chunlei Zu personal homepage (NOT READ; no public homepage located via web search).
- On Zenodo REST API (`https://zenodo.org/api/records`), field-qualified `title:` queries for `tournaments AND "maximum cuts"`, `bisection AND excess`, and `almost AND square AND tournament`, plus `Kawarabayashi AND tournament`, timed out (`curl` exit 28 at 15–25 s). All five full-text queries (`tournament AND bisection`, `tournament AND cut`, `tournaments AND "maximum cuts"`, `bisection AND excess`, `almost AND square AND tournament`), plus `2612.18070`, `Picasarri`, `title:tournament AND title:bisection`, and `title:tournament AND title:cut`, returned HTTP 200 sorted `mostrecent`, supplemented by indexed web searches on `zenodo.org`.

#### Binding Channel Audit

All 20 required channels were scanned fresh between 2026-12-14 21:45 UTC and 21:52 UTC. Every status below is from a tracker or repository API/clone check as noted.

| Channel | URL (Read Status) | Scan Time (UTC) | Scope Checked and Findings | Channel Verdict |
| --- | --- | --- | --- | --- |
| FlareZ123/sniper | [GitHub repo](https://github.com/FlareZ123/sniper) (READ via local clone pull) | 2026-12-14 21:46Z–21:48Z | Pulled to HEAD `555f96380` (`21:46:22Z`). Scanned `problems/`, `results/`, `README.md` for `2612.18070`, `18070`, `Kawarabayashi`, `Picasarri`, `Zu`, `bisection`, `tournament`, `almost square`. Zero matches on `2612.18070` or tournament bisections; tournament folders (`sikora-kuc-tournament-parity`, `karpov-unit-tournament-scores`, `tournament-local-transitive-flattening`, `oriented-eternal-tournament-equality`) are unrelated. | UNTOUCHED (from a tracker) |
| trureturing | [GitHub repo](https://github.com/the-omega-institute/trureturing) (READ via API) | 2026-12-14 21:46Z–21:48Z | `pushed_at` `21:43:12Z`; newest commits through `a5d293b` (`21:39:22Z`, Pell threshold, Chainlink, six-cycle) unrelated. Org code search for `2612.18070`, `"tournament bisection"`, `Picasarri`: 0 hits. | UNTOUCHED (from a tracker) |
| trureturing-requests | [GitHub issues](https://github.com/the-omega-institute/trureturing-requests/issues) (READ via API) | 2026-12-14 21:46Z–21:49Z | Newest issues through `#2108` (`21:44:24Z`, Legendre / cooling codes) unrelated. Issue search for `18070` (0), `Kawarabayashi` (0), `tournament` (4 unrelated: `#1866`, `#2033`, `#1924`, `#1120`), `bisection` (13 unrelated). | UNTOUCHED (from a tracker) |
| octopus-sios/math-killer | [GitHub repo](https://github.com/octopus-sios/math-killer) (READ via API) | 2026-12-14 21:46Z–21:48Z | `pushed_at` `2026-12-12T22:40:03Z` (predates `2612.18070` announcement). Scoped code search for `tournament` (0) and `bisection` (0). | UNTOUCHED (from a tracker) |
| ghywel/placego | [GitHub repo](https://github.com/ghywel/placego) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `2026-11-17T20:05:33Z`. Combined code search `tournament bisection`: 0 hits; standalone `tournament` hits are archived `G335` files. | UNTOUCHED (from a tracker) |
| KenWuqianghao/kenwu-lab + site | [GitHub repo](https://github.com/KenWuqianghao/kenwu-lab) and [lab site](https://kenwu.is-a.dev/lab) (READ) | 2026-12-14 21:46Z–21:50Z | Repo `pushed_at` `2026-12-10T23:20:10Z`; code search `2612.18070` (0), `bisection` (0). Live lab page (58 KB) has 0 hits for `2612.18070`, `Kawarabayashi`, `Picasarri`, `bisection`, `almost square`; 1 unrelated hit (`tournament-travel-schedules/`). | UNTOUCHED (from a tracker) |
| Zenodo API | [Zenodo records API](https://zenodo.org/api/records) (READ) | 2026-12-14 21:47Z–21:52Z | Sorted `mostrecent`, HTTP 200: `tournament AND bisection` (0; title-only 0), `tournament AND cut` (30, newest 2026-12-10 spectral/clique/Ramsey; title-only 0), `tournaments AND "maximum cuts"` (0), `bisection AND excess` (8, newest 2026-12-14 power-stage/LC oscillator papers), `almost AND square AND tournament` (18, newest 2023-09-28 ESPnet2 ASR models), `2612.18070` (0), `Picasarri` (0). Indexed web search on `zenodo.org`: 0 matches. | UNTOUCHED (from a tracker) |
| lean4human | [GitHub org](https://github.com/lean4human) (READ via API) | 2026-12-14 21:46Z–21:49Z | Newest 15 pushed repos through `21:46:30Z` all unrelated. Org code search for `2612.18070` (0), `Kawarabayashi` (0), `tournament bisection` (0). | UNTOUCHED (from a tracker) |
| teorth/optimizationproblems | [GitHub repo](https://github.com/teorth/optimizationproblems) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `2026-12-14T16:21:19Z`. Code search for `tournament bisection`: 0 hits; 1 `tournament` hit (`constants/96a.md`) and 3 `bisection` hits (`1b.md`, `41b.md`, `86a.md`) unrelated. | UNTOUCHED (from a tracker) |
| aftd-platform | [GitHub repo](https://github.com/rainwangphy/aftd-platform) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `21:40:18Z`; newest commit `c98cdd4` (`17:43:42Z`). Code search for `tournament bisection`: 0 hits; `2612.18070` global search 0 hits. | UNTOUCHED (from a tracker) |
| derekblair/math-proofs | [GitHub repo](https://github.com/derekblair/math-proofs) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `20:53:01Z`; newest commits through `#170` (`20:24:50Z`) unrelated. Code search for `tournament bisection`: 0 hits. | UNTOUCHED (from a tracker) |
| Luminary | [Luminary papers](https://research.luminaryoddities.org/papers) (READ) | 2026-12-14 21:48Z–21:50Z | Full page (162 KB): 0 hits for `2612.18070`, `Kawarabayashi`, `Picasarri`, `bisection`, `almost square`. All 4 tournament titles (carousel inducibility, alternating transitive sets, transitive triples, equal in-degree parity) are unrelated. | UNTOUCHED (from a tracker) |
| hexagonmath.org | [Hexagon API](https://hexagonmath.org/api/v1/works) and [homepage](https://hexagonmath.org/) (READ) | 2026-12-14 21:45Z–21:48Z | API queries: `2612.18070` (0), `Picasarri` (0), `almost square` (0), `Kawarabayashi` (1 unrelated surface-minor work `2611.01149v1`), `tournament` (5 unrelated), `bisection` (5 unrelated). | UNTOUCHED (from a tracker) |
| Palomar | [Palomar API](https://data.palomar-registry.org/api/v1/results) (READ) | 2026-12-14 21:48Z–21:50Z | Revision 2710 (2,755 results). Queries: `2612.18070` (0), `Picasarri` (0), `Kawarabayashi` (1 unrelated planar choosability), `bisection` (4 unrelated), `tournament` (14 unrelated; newest `2026-12-14-000053` fractional packings of \(TT_4\)), `almost square` (9 unrelated). | UNTOUCHED (from a tracker) |
| isitsolved | [isitsolved API](https://isitsolved.com/api/problems) (READ) | 2026-12-14 21:48Z | Full problem list (44 problems, 30 KB): 0 hits for `2612.18070`, `Kawarabayashi`, `Picasarri`, `bisection`, `tournament`, `almost square`. | UNTOUCHED (from a tracker) |
| Left to Solve | [Direct endpoint](https://lefttosolve.com/api/problems/arxiv-2612.18070), [search API](https://lefttosolve.com/api/problems), and [GitHub repo](https://github.com/lefttosolve2/open-math-agents) (READ) | 2026-12-14 21:46Z–21:49Z | Direct endpoint `/api/problems/arxiv-2612.18070` returned HTTP 404 `{"error":"not_found"}`. Search API `q=2612.18070` (8 unrelated MathOverflow IDs), `q=Picasarri` (0), `q=Kawarabayashi` (3 unrelated), `q=tournament bisection` (unrelated tournament conjectures). `open-math-agents` HEAD `a880968` (`21:42:39Z`), code search `2612.18070` (0) and `"tournament bisection"` (0). | UNTOUCHED (from a tracker) |
| Dugongue/MathProofs | [GitHub repo](https://github.com/Dugongue/MathProofs) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `21:45:54Z`; newest commits through `38d7092` (`21:47:09Z`, border rank, coordinate copying, fair division, complementarity) unrelated. Code search for `tournament bisection`: 0 hits. | UNTOUCHED (from a tracker) |
| cole-dexter/research | [GitHub repo](https://github.com/cole-dexter/research) (READ via API) | 2026-12-14 21:46Z–21:49Z | `pushed_at` `2026-12-13T02:32:13Z`. Code search for `tournament` (1 unrelated target list) and `bisection` (23 Fibonacci bisection prefix files). | UNTOUCHED (from a tracker) |
| proofsandpeople.org | [Homepage](https://proofsandpeople.org/) and [public feed](https://proofsandpeople.org/public-data.json) (READ) | 2026-12-14 21:45Z–21:52Z | Homepage refreshed (`20:58:56Z`) and full `public-data.json` feed (62.8 KB, 21 published projects): 0 hits for `2612.18070`, `Kawarabayashi`, `Picasarri`, `bisection`, `tournament`, `almost square`. | UNTOUCHED (from a tracker) |
| Global GitHub search | [GitHub search API](https://api.github.com/search/code) (READ via authenticated CLI) | 2026-12-14 21:47Z–21:48Z | Code search `2612.18070`: 8 hits total, only the author's homepage (`lucaspicasarri.github.io`), 3 daily arXiv RSS/radar feeds (`ehijano/rss_fetch`, `yizhuan/research-radar`), and 4 unrelated numeric coincidences. Code search `"Maximum cuts of tournaments"`: 4 hits (same author homepage + RSS/radar feeds). Global issue search and repo search for `2612.18070` and `"Maximum cuts of tournaments"`: 0 hits. | UNTOUCHED (from a tracker) |
