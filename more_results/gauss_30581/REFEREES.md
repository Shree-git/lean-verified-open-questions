# Referee and coordinator record: gauss_30581

## Coordinator record

- Pick: the arXiv listing of Monday 21 December 2026. The coordinator read the conjectures and the paragraph "What is missing for Conjecture 6.2 in general" in the TeX source of version 1 before the work started.
- Author: a GPT-family agent. A second author of another model family worked independently on the same targets for a short time and was stopped when the first packet had two referee verdicts. It found no proof route of its own and no counterexample; it reports exact searches of its own (not run again by the coordinator, not in this folder): no zero of the reduced sum of Conjecture 9.1 for odd non-squarefree w with w·P ≤ 12,000, and no failure of Conjecture 9.2 for odd non-squarefree w ≤ 1377.
- Versions: version 1 (SHA-256 of its SHA256SUMS: e0dc05d6dad59811128ff6cceeacb48d4bc00f7a082a750668c1f337cd230786) was refereed. The listed packet is version 2 (0b0644896314109f3938f862e5058fbf329b0bf0687dcb15d244071fc6bb4701) = version 1 with the wording notes of the two referees applied (six passages of PROOF.md; statements A and B and a Limits section in the packet's INDEX.md). The coordinator read the full diff: no mathematical change; `code/check.cpp` and `logs/check.log` are byte-identical.
- Referee 1 (Gemini family): PASS, no fatal and no must-fix finding, 2 wording notes. Own exact program (`referee/referee_1/verify_gauss.cpp`): A on 32 small parameter sets and on W = 225 with P = 4; B on 17 moduli up to W = 900; the one-prime box lemma for N = 9, 25, 27, 49. The coordinator compiled and ran this program again: the same four result lines, 0 mismatches. This review took seven minutes and marks every step correct; read it as one referee of limited depth.
- Referee 2 (Opus family): PASS, no fatal and no must-fix finding, 6 wording notes. Own exact program (`referee/referee_2/exact_ab.cpp`, 83 configuration lines, 0 mismatches: A with W = 225 and P = 4, 7, 8; B at W = 450, 900, 1800, 882, 1350; moduli divisible by 4 and by 8), a negative control with weakened predictions (hundreds of mismatches, as it must be), exhaustive exact tests of the three intermediate lemmas of the proof of B (`lemmas.py`), and a numeric margin check of the Fourier maximum claim (a floating-point check of an inequality that is proved by hand; smallest margin 9.7e-4). The coordinator compiled the exact program again and ran the B configurations for 20 seconds: 25 lines, 0 mismatches, including W = 450, 900, 1800.
- Coordinator's own checks (`referee/coordinator/`):
  - `own_check.py`: prefix sums of the roots of unity modulo a 61-bit prime with a primitive root of the right order. A sum that is nonzero modulo the prime is nonzero, so "all prefix values in one period are different" is a rigorous proof that no interval sum of length below the period is zero. Where the test compares "zero" with a prediction, every disagreement is decided by an exact integer reduction modulo the cyclotomic polynomial.
  - A defect of this tool, found and corrected during the work: for the modulus 122 the first version chose the Mersenne prime 2^61 − 1, in which 2 is a root of unity, and reported a zero for B at W = 122, u = 100, b = 1, start 42, length 3. The exact test shows that this sum is not zero (it is 2ζ^30 + ζ^113). The prime choice was changed and the exact test was added. No counterexample was found at any time.
  - Runs (logs `T1.log`, from the first version of the program, whose test for Conjecture 9.1 is the one-sided rigorous one, and `rerun3.log`, from the listed version): Conjecture 9.1, all non-squarefree w with q ≤ 200 and v ≤ 9: 53,146 parameter sets, 49,953,475,784 interval sums, all nonzero; Conjecture 9.1, all cases with q ≤ 60 and v ≤ 12: 55,366 parameter sets; Conjecture 9.2: every odd w ≤ 601, every start modulo 2w, every length up to 2w; B: every parameter set with even W ≤ 56, and W ≤ 260 with the leading coefficient normalized by a Galois automorphism; A: W ≤ 60, 3 ≤ P ≤ 9 (220,913 parameter sets; an earlier run covered W ≤ 48, P ≤ 11).
  - Hand check: the cyclotomic tools and the descent by one prime for statement A (lift coefficients, restriction to p | k, the bound |L − p·l| ≤ p − 1, zero sums on the progressions of the adjusted interval, p·H(x) = a sum of at most two roots of unity, the norm argument, the replacement of the phase). No defect found. The coordinator did not check by hand: the centre case of the descent for B, the case W = 2^a·p^e of A, the signed box lemma and the two-prime Fourier argument. These rest on the two referees and on the exhaustive tests of referee 2.
  - Application check: the source's Lemma 4.1 (the main lemma) holds for every w; A with modulus w and P ≥ 3 gives Conjecture 9.1; the rule for T agrees with the source's Theorem 5.9(ii) on even squarefree w.
- Importance (three blind AI raters, 21 December 2026): A, A (lower A; B defensible), A. Their common reasons: the source names the obstacle and the result removes it for every modulus; the problems are recent and have a small audience; most of the frame is the source's. One rater notes that the same statements seem to settle the case left open in the source's Theorem B (q ≡ 2 mod 4, b even, q/b odd, q/2 not squarefree); this folder does not claim it.
- Sensitivity: the source preprint is the work of a doctoral student (his acknowledgements name his thesis advisor, F. Chamizo) and was posted on 18 December 2026. The owner of this repository decides if and how the author is told.
- Searches (21 December 2026, by the coordinator): eight public result repositories (file lists and new commits), GitHub code, issue and repository search, Zenodo titles through DataCite, the arXiv API, web search. No earlier proof found. A negative search is not a proof of novelty.
- Limits: AI checks only.


## Referee 1 report (Gemini family)

### Independent Referee Review — version 1 of the packet

- **Timestamp (UTC)**: 2026-12-21 03:56:48Z
- **Packet**: version 1 of the packet (`INDEX.md`, `PROOF.md`, `code/check.cpp`, `logs/check.log`; `SHA256SUMS` sha256 `e0dc05d6...`, all 4 entries `OK`)
- **Verdict**: **PASS**
- **Findings**: 0 P0 (fatal), 0 P1 (must fix), 2 P2 (minor clarity notes).

---

#### 1. Line-by-Line Audit of `PROOF.md`

##### Two arithmetic assertions (lines 9–26) — CORRECT
- Sufficiency in **A**: expanding `Q(k + T(W)) - Q(k)` confirms invariance mod `W` in both cases of `T(W)` (`a = 1, b` odd; `a >= 2, b` even; and `T(W) = W` otherwise). Since `(T(W), P) = 1`, `theta^{T(W)}` is a primitive `P`-th root of unity, so geometric summation gives vanishing on every block of length `P T(W)`. Empty intervals (`L = 0`) vanish trivially.
- Sufficiency in **B**: for `a >= 2`, `(u, W) = 1` and `b` odd imply `u d + b == W/2 (mod W)` has a unique solution `d`, which is odd. For `a = 1`, `u` even and `(u, n) = 1` give a unique solution mod `n` and a unique odd lift mod `2n`. Then `Q(d - k) - Q(k) = (d - 2k)(u d + b) == W/2 (mod W)` negates the phase, and `W | D - d` forces `D` odd (hence `L` even) and pairs `k` with `D - k` (with `Q(D - k) == Q(d - k) mod W`). Translation by `W/2` negates the phase in both `a = 1` and `a >= 2`, so `W | L` gives vanishing. Negative-integer intervals are handled identically.

##### Cyclotomic tools (lines 28–45) — CORRECT
- CRT split at `p^e || W` (`p` odd), translation to `w | b` (preserving parity of `b`, shifting `d` to `d - 2t` so `D - d` is invariant and `w | d` since `w | W/2`): exact.
- Minimal polynomial / lift rule: since `(P m, w) = 1`, `Phi_w(X) = sum_{i=0}^{p-1} X^{i h}` is irreducible over `Q(zeta_{P m})`. Dividing a polynomial of degree `< w` by `Phi_w` leaves a quotient of degree `< h`, so all `p` lifts `r + i h` of each `r mod h` carry equal coefficients.
- `e = 1`: nonzero scalar multiple of squares misses `(p - 1)/2 >= 1` residues mod `p`, forcing all `p` coefficients to vanish; deleting `p` and removing the unit multiplier on `Q` via `Gal(Q(zeta_{P m})/Q)` fixing `theta` preserves vanishing, hypotheses, and the centre `d (mod W/p)` (as `W/2 == (W/p)/2 mod W/p` for odd `p`).
- `e >= 2`: `p | k` corresponds to exponent classes divisible by `p`, a union of complete lift classes mod `h` (since `p | h`), so the restricted sum vanishes; setting `k = p j` produces an instance at `W/p^2` with `u`, `b/p` (same parity as `b`), twist `theta^p` (still order `P`), and reduced centre `d'` satisfying `p d' == d (mod W/p)`.
- Unit-root coefficient `H(x)` (`p \nmid x`): `(x + i h)^2 == x^2 + 2 i x h (mod w)` sweeps all `p` lifts of `x^2 (mod h)`, so `H(x + i h) = H(x)`.

##### Descent by one prime (lines 46–61) — CORRECT
- Strong induction on `W` is well-founded (`W/p^2 < W/p < W`), and the statement invoked at `W/p^2` and `W/p` is identically the statement being proved (same `a`, same parity of `b`, same coprimality of `u` and `P`).
- Endpoint adjustment: for `l > 0`, `L = p l + (s + t + 1 - p)` with `0 <= s, t < p` gives `|L - p l| <= p - 1 < p`; for `l = 0`, `L < p`. In the centre case of B, shortening the longer overhang to `min(s, t)` changes one end by `|s - t| < p` and gives `D_0 = p(A' + B') == d (mod W/p)`.
- Vanishing on `I_0` for `k == +-x (mod h)` (`p \nmid x`): verified in A (length multiple of `P T(m)` per class), B-length (length multiple of `m` per class, half-shift negates `V`), and B-centre (`D_0 == 0 mod h` and `D_0 == d mod m`, reflection swaps `x` and `-x mod h` and negates `V`).
- Norm step: `p H(x)` equals up to sign the sum of `V(k)` over `k == +-x (mod h)` in the `< p <= h` difference segment, which meets each of the two disjoint classes `x, -x (mod h)` at most once — hence at most two roots of unity. Every conjugate of the algebraic integer `H(x)` has modulus `<= 2/p <= 2/3 < 1`, so `N(H(x)) = 0` and `H(x) = 0`.
- Replacement of `w` by `w/p`: units vanish by `H = 0`; multiples of `p` (`k = p j`) vanish by geometric summation (A), half-shift `(m/2) p^{e-2}` (B-length), or reflection in `p(A' + B') == 0 (mod w/p)` (B-centre), since `e(alpha Q(p j)/(w/p))` has period dividing `p^{e-2}` in `j`. Resetting the CRT unit by a Galois automorphism fixing `theta` and invoking induction at `W/p` yields `(1)`.

##### Proof of A (lines 63–83) — CORRECT
- `W = 2^a`:
  - `a = 0, 1`: direct geometric summation (`P` odd when `a = 1`).
  - `a >= 2, b` even: `Phi_{2^a}(X) = X^{2^{a-1}} + 1` preserves parity of exponents and `Q(k) == k (mod 2)`, so even and odd subsums vanish separately at `W' = 2^{a-2}` with linear terms `b/2` and `u + b/2` of opposite parity. For `a = 2`, both counts are multiples of `P >= 3` differing by `<= 1`, hence equal (`2P | L`); for `a >= 3`, one child has full period `2^{a-2}` (`T(2) = 2` at `a = 3` when `b_i` is even, `T(2^{a-2}) = 2^{a-2}` at `a >= 4` when `b_i` is odd), forcing `P 2^{a-1} | L`.
  - `a >= 2, b` odd: `Q(k) - Q(x) = (k - x)(u(k + x) + b)` has opposite-parity factors, so the two distinct roots mod `W` are `x` and `d + H_0 - x`; lift relation gives `B_0(x) = B_0(d - x)`. After removing full blocks `2 P H_0` and complementing, `0 < L <= P H_0`, every progression count `l_i in [0, P]`, and `|1 - (-theta^{H_0})^l|` determines `l` on `[0, P]` (since `-theta^{H_0}` has order `2P`). With `c_0 = (d - 2A) mod H_0` odd (`1 <= c_0 <= H_0 - 1`) and `L >= 2`, both `i = 0, 1` have `1 <= l_i <= P` (`S(l_i) != 0`), reflect to `c_0, c_0 - 1 in [0, H_0 - 1]` with the same translation sign `(-1)^q`, and cancelling `S(l_i)` yields `theta^2 = 1` (even at `H_0 = 2, c_0 = 1`), contradicting `P >= 3`.
- Two or more odd prime factors: `lcm` of the two divisibilities in `(1)` gives `P T(W) | L`.
- `W = 2^a p^e` (`e >= 1`):
  - Reduction modulo a prime `frak{p} | 2` when `a >= 1`: all `2^a`-th roots reduce to `1`; since `P` is odd, `X^P - 1` stays separable mod `frak{p}`, so `theta` keeps order `P` and `(2)` holds in characteristic 2 (or characteristic 0 when `a = 0`).
  - Reducing `L` modulo `P w` and complementing gives `L_* = j P h` with `1 <= j <= (p - 1)/2`, so every occupied class has count in `[1, ceil(j P / p)] subseteq [1, P - 1]`, hence `G(x) != 0` in both characteristic 0 and characteristic 2.
  - `e = 1`: `G(0) = 0` rules out `L_* >= p`; for `L_* < p`, negation-invariance of the occupied interval gives two middle adjacent residues, forcing `theta = -1` (contradicting `P >= 3` in both char 0 and char 2).
  - `e >= 2`: at most 4 cyclic edges are bad; any good unit edge gives `(theta - theta^{-1}) G(x) = 0 => theta^2 = 1` (impossible in both char 0 and char 2). For `p >= 5`, `3h - 1 - 6h/p >= 8 > 4`; for `p = 3, e >= 3`, `j = 1, P >= 4` forces all `w` classes occupied with `w/3 >= 9 > 4` unit edges.
  - `w = 9`: `j = 1, P >= 4`, all 6 units occupied; the 6 disjoint arcs of lengths `1, 2` between consecutive units contain at most 4 bad edges, so a good arc of length `s in {1, 2}` forces `theta^{2s} = 1`. In char 2 (`P` odd) this is impossible; in char 0 only `P = 4` (`L_* = 12`) remains. Count-1 (`|G| = 1`) and count-2 (`|G| = sqrt(2)`) magnitudes differ, so opposite units have equal counts and first representatives with twist ratio `-1`; among the 3 adjacent unit edges `(1, 2), (4, 5), (7, 8)`, at most 2 cross the start or its reflection, and the remaining edge forces `theta^2 = 1`, contradiction.

##### Proof of B (lines 84–176) — CORRECT
- Exchange of `L` and `delta = D - d` mod `W` (replacing `A` by `d - A + 1` with `d` sufficiently negative) and the `W = 2^a` base case via the Fourier coefficient at frequency `1`: exact.
- Reduction to 1 or 2 odd prime factors, relation `(3)` (`F + F o sigma_p = 0` on `2k != d mod p`), and `W/r`-invariance of `K = F + F o sigma_p + F o sigma_r + F o sigma_p sigma_r` on classes coprime to primes of exponent `>= 2`: exact.
- Two odd prime factors (lines 107–140): identity `(4)`, Fourier ratio `(5)` (common numerators cancel because `2r | l`, `2p | v`, `eps == -1 mod p`, `eps == 1 mod r`), strict maximality of `|sin(zx)|/sin x` at `x = pi/B_*` for `2 <= z <= B_*/2` (`t cot t` strictly decreasing on `(0, pi)` and `1/sin(pi/z) < 1/sin(pi/(2z)) <= f(pi/B_*)`), and the explicit `i, i'` constructions for `M = 1` and `M >= 2` (including `s_0 = 3` when `M == +-1 mod pr`, where `M >= 14` and `(M - s_0) n_0 >= M + 1`): all exact.
- One odd prime factor (lines 142–175): identity `(6)`, backward-difference signed-mass identity `Y(t) + Y(t - 1) = S(t) - S(t - l)`, box lemma `(7)` (forcing `2N | a_0`, or `e >= 2, p | a_0, b_0 == +-1 mod 2N`), and the final run-length / residue-stepping contradiction for `M = 1`, `M = 2` (`N >= 9`), and `M >= 4`: all exact.

##### Applications to T1, T2, T3 (lines 177–216) — CORRECT
- **T1 (`conj:13.2`)**: `lem:8.1` applies with no squarefree assumption; excluding `v = 2, q` odd forces `P >= 3`; Assertion A with `W = w` (odd, `T(w) = w`) gives `P w = v q | L`.
- **T2 (`conj:13.3`)**: `(-1)^k e(a k^2/w) = e((2a k^2 + w k)/(2w))`; Assertion B with `W = 2w, u_B = 2a, b = w` has odd centre `d = w`, giving `2w | L` or `2w | D - w`, equivalent (since `L, D` have opposite parity) to `L` even and (`w | L` or `w | D`).
- **T3 (CRS Conjecture 6.2)**:
  - `lem:12.2` holds without squarefreeness; at nonsingular interior points, `1 <= L <= q` (odd `q`) and `1 <= L' <= q/2` (even `q`), including at equality in the no-fragmentation thresholds (`Lambda = q` or `q/2`).
  - `2 N_0 Lambda` not an odd integer: at `v = 1`, `thm:6.2` (odd `q`), `cor:6.3` (`q == 2 mod 4`, `b_+-` odd), and `thm:6.6` (`4 | q`, `b_+-` even) apply with all hypotheses satisfied; at `v >= 2`, `P >= 3` and Assertion A requires a divisor `>= vq > q` (odd `q`) or `>= vq/2 > q/2` (even `q`), ruling out plateaux.
  - `z = 2 N_0 Lambda` odd: Assertion B at `W = 2q` (odd `q`) or `W = q` (even `q`, shifting `tilde{a}` by `q/2` when `q == 2 mod 4` using `j^2 - j` even) rules out `W | L` and leaves a single odd target value of `D(x) in [0, q]` or `D_J(x) in [-q/2, 0]`, yielding a single level interval `I^*` whose closure is the unique plateau (combining `CRS Theorem 6.1`, `Proposition 3.2`, continuity across the finitely many singular points, and maximality).

---

#### 2. Minor Notes (P2, Non-Blocking)
1. **P2 (line 175)**: State explicitly in one clause that `delta = D - d` is even because `L = 2 M j h` is even (making `D` odd, matching odd `d`), used both for `M = 1` (`u_0 = delta` even) and for even `M` (constant runs of `u_i` have even length).
2. **P2 (line 198)**: Note that at equality in the no-fragmentation thresholds (`Lambda = q` or `q/2`), the count bound `1 <= L <= q` (or `1 <= L' <= q/2`) is used at nonsingular interior points (where the transformed interval of length 1 contains exactly 1 integer).

---

#### 3. Independent Exact Verification (`verify_gauss.cpp`, `verify_gauss.log`)
Wrote a standalone C++17 exact cyclotomic verifier using explicit reduction modulo `Phi_n(X)` (computed from first principles) cross-checked against CRT-fibre reduction — zero floating-point arithmetic, testing negative-integer intervals and empty intervals (`L = 0`):

- **Assertion A (base/small)**: 32 tuples covering `W in {1, 2, 4, 8, 16, 9, 18, 25, 27, 36}`, both parities of `b`, `P in {3, 4, 5}`, all starts `A in [-W, W - 1]`, all `L in [0, P T(W)]`: **0 mismatches**.
- **Assertion A (two repeated odd primes)**: `W = 225 = 3^2 * 5^2`, `P = 4` (exact `Phi_900`), 275 starts × 900 lengths: **0 mismatches**.
- **Assertion B**: 17 moduli including `W in {2, 4, 8, 16, 18, 36, 50, 72, 100, 150, 300}` and two repeated odd primes `W = 450 = 2 * 3^2 * 5^2`, `W = 900 = 4 * 3^2 * 5^2` (exact `Phi_W`), all starts mod `W` × all lengths `1..W`: **0 mismatches**.
- **Intermediate lemma (one-prime box lemma `(7)`)**: exhaustive check over all `j in [1, p - 1]`, even `a_0`, odd `b_0` mod `2N` for `N in {9, 25, 27, 49}`: **0 mismatches**.
- Total runtime: `0.62s` under `ulimit -v 3000000`.


## Referee 2 report (Opus family)

### Referee report: version 1 of the packet (assertions A, B and conjectures T1, T2, T3)

Referee: independent referee (AI checks only). Work window 03:49:56Z to 04:04Z on 21 Dec (UTC, from `date -u`).
Packet: version 1 of the packet, read-only. `sha256sum -c SHA256SUMS` passed for all 4 files. SHA256SUMS itself has sha256 e0dc05d6dad59811128ff6cceeacb48d4bc00f7a082a750668c1f337cd230786.
Source: A. Pulido Iniesta, arXiv 2612.30581v1, together with the CRS paper (arXiv 2409.06058) as quoted there.

#### Verdict

PASS (with P2 editorial notes only).

- I re-derived every step of PROOF.md by hand, with particular attention to the descent and to the proof of B. I found no ERROR and no GAP that would need a mathematical change.
- I wrote my own exact programs and ran them independently:
  - an exact cyclotomic zero test of A and B;
  - exhaustive tests of the three B-proof cores (the box lemma (7), the one-prime core, and the two-prime core with the explicit progression);
  - a margin check of the Fourier maximum claim.
- There were 0 mismatches and 0 failures in every run.
- A deliberately mutated prediction was detected immediately (negative control), so the harness is sensitive.

The packet is conditional on two cited CRS results, Prop. 3.2 and Thm. 6.1. The packet says so explicitly. I checked their use but did not re-prove them.

#### Findings

No P0 or P1 findings. The P2 findings are wording or brevity issues; the mathematics is right in each case.

| # | Sev | Location | Finding |
|---|-----|----------|---------|
| 1 | P2 | Descent, "the change is shorter than p ≤ h" | Should state the actual reason: fewer than p ≤ h consecutive integers contain at most one element of each class mod h. So each of ±x contributes at most one lift, and pH(x) is ± a sum of at most two roots of unity. |
| 2 | P2 | Descent, "unit multipliers can be reset" | Make the automorphism explicit: σ_c with c ≡ (multiplier) mod m-part and c ≡ 1 mod P (CRT, since P is coprime to W). This fixes θ. |
| 3 | P2 | B, K-invariance | The identity σ_r = σ_p σ_r ∘ σ_p (all σ's are commuting involutions) is used implicitly when the four terms of K are regrouped. It should be stated. |
| 4 | P2 | B two-prime, equation (5) | "Cancelling common numerators" uses εl ≡ −l and εv ≡ v mod 2pr. These follow from ε ≡ −1 mod p, ε ≡ 1 mod r, 2r \| l and 2p \| v. State them in one line. |
| 5 | P2 | T3, boundary Λ = q/2 and Λ = q | The claim that the counting bounds still hold at threshold equality is correct but terse. A one-line count should be added. |
| 6 | P2 | Applications | CRS Prop 3.2 and Thm 6.1 are used as black boxes, and the packet says so. Their hypotheses (a nonsingular interior point, and the plateau definition) match the statement used. |

#### Step-by-step table (PROOF.md)

| Step | Status | Notes from my re-derivation |
|------|--------|-----------------------------|
| Statement of A and B, and the definition of d (a=1: odd lift) | CORRECT | d exists, is unique and odd. The program asserts that d is odd and that ud+b ≡ W/2 in every B case. |
| Sufficiency (line 26) | CORRECT | See (i)–(iii) below. |
| Translation normalisation to w \| b | CORRECT | It keeps the parity of b and keeps D − d. |
| Lift coefficients over Q(ζ_{Pm}) | CORRECT | Φ_w stays irreducible over Q(ζ_{Pm}), since gcd(w, Pm) = 1. Writing f = Φ_w g with deg g < h forces c_{r+ih} = g_r, so the coefficient is constant on each lift class. |
| e = 1 deletion | CORRECT | All coefficients vanish because the squares miss a residue. W/2 ≡ m/2 mod m. |
| e ≥ 2, restriction to p \| k | CORRECT | With p \| b, the multiples of p form a union of lift classes. k = pj gives W/p², b/p, θ^p and T(W/p²) = T(W)/p². Also p d′ ≡ d mod W/p, for both a ≥ 2 and a = 1. |
| Use of the induction at W/p² and at W/p | CORRECT | See (iv) below. |
| Endpoint adjustment, fewer than p terms | CORRECT | \|L − pl\| ≤ p − 1. In the centre case, trimming the longer overhang gives centre p(A′+B′) ≡ d mod W/p, and the change at one end is again below p. |
| Unit progressions vanish on I₀ | CORRECT | See (v) below. |
| Norm argument (H(x) = 0) | CORRECT | Every conjugate of H(x) has modulus ≤ 2/p < 1 and H(x) is an algebraic integer, so N(H) = 0. |
| Phase replacement w → w/p | CORRECT | See (vi) below. |
| A: W = 2^a | CORRECT | Covers a = 0, a = 1, and a ≥ 2 with b even (parity subsums, P ≥ 3). For a ≥ 2 with b odd: the two roots, B₀(x) = B₀(d−x), magnitudes give counts in [0, P], and the same sign forces θ² = 1, a contradiction. |
| A: two odd primes | CORRECT | Take the lcm of the conditions in (1). |
| A: W = 2^a p^e | CORRECT | Reduction mod a prime over 2 (P is odd). L* = jPh with j ≤ (p−1)/2. For e = 1, the middle pair forces θ = −1. For e ≥ 2, the edge count exceeds 4 bad edges for p ≥ 5, and the whole cycle is used for p = 3, e ≥ 3. |
| A: w = 9 | CORRECT | Only P = 4 is possible (arcs of length 1 or 2). The bad sets of edges (1,2), (4,5), (7,8) are {2,8}, {4,5}, {8,2}, so at most two edges are bad. |
| B: F = B₀ − B₀(·+δ), and the exchange of L and δ | CORRECT | The start becomes d − A + 1; the added segment is d-symmetric. |
| B: m-component signed difference, and N = 1 | CORRECT | The Fourier factor is (1 − e(L/W))(1 − e(−δ/W)). |
| B: at most two primes left (pigeonhole) | CORRECT | |
| B: relation (3) | CORRECT | Re-derived as B₀(x,y) + B₀(d−x,y) − B₀(x,d−y) − B₀(d−x,d−y) = F(k) + F(σ_p k). Fixed points are doubled. |
| B: K-invariance (f ≥ 2 and f = 1) | CORRECT | See P2 #3. |
| B two-prime: i′, C_i, (4), ε, (5) | CORRECT | Solvable because d − 2A ≡ −1 mod n₀. Formula (4) was checked by hand and also asserted by the program for every tested configuration. |
| B two-prime: Fourier maximum claim | CORRECT | t cot t decreases, and f(π/B) ≥ 1/sin(π/2z) > 1/sin(π/z). Numerically, the minimum margin over 11 values of B* is > 9e-4. |
| B two-prime: explicit choices (M = 1; M ≥ 2 with s₀ ∈ {1, 3}) | CORRECT | Range checks pass, and z ∉ {0, ±1}. The program asserted these ranges, the s₀ = 3 path (M = 32, pr = 33), and that this progression satisfies the allowed-class condition. |
| B one-prime: Y(t) + Y(t−1) = S(t) − S(t−l) | CORRECT | Re-derived with mass bookkeeping. |
| B one-prime: box lemma (7) | CORRECT | Totals are a multiple of 2p with \|·\| ≤ 4. Σ\|D\| ≥ 2p, adjacent pairs, p \| a₀, and b₀ ≡ ±1 mod 2N by oddness. Tested exhaustively. |
| B one-prime: final run argument | CORRECT | See (vii) below. |
| T1 | CORRECT | P = 2 occurs only when v = 2 and q is odd, and the packet excludes that case. T(w) = w and Pw = vq. |
| T2 | CORRECT | W = 2w, u = 2a, b = w, d = w. L and D have opposite parity. |
| T3, non-existence | CORRECT | See (viii) below. |
| T3, uniqueness | CORRECT | See (ix) below. |
| Well-foundedness | CORRECT | Recursion goes to W/p, W/p² and 2^{a−2}. Only the "only if" direction is used, for all intervals (including empty ones and negative starts), all u, b and twists. That is exactly the statement being proved. |

Details of the longer rows:

- (i) Sufficiency: Q(d−k) − Q(k) = (d−2k)(ud+b) ≡ W/2.
- (ii) Translation by W/2 negates the phase in B, for both a ≥ 2 and a = 1.
- (iii) Translation by T(W) fixes the phase in A, including a = 1 with b odd, since n(un+b) ≡ 0 mod 2n.
- (iv) Induction use: the hypotheses at W/p² and W/p are of the same kind as the statement being proved (unit u, the same b parity class and twist order). The relevant periods are T(W/p²) and T(W)/p.
- (v) Unit progressions on I₀:
  - in A, advancing by hT(m) keeps the m-phase and multiplies the twist by a primitive P-th root;
  - in B, length case, a full cycle mod m sums to zero;
  - in B, centre case, reflection swaps ±x with a sign change.
- (vi) Phase replacement w → w/p:
  - on units, use H = 0 and k ≡ ±x ⟺ k² ≡ x² mod h;
  - on multiples of p, the new p-part has period dividing p^{e−2};
  - the shift by m p^{e−2}/2 negates the phase;
  - the centre satisfies ≡ 0 mod w/p;
  - multipliers are reset (P2 #2).
- (vii) One-prime final run argument:
  - for M = 1, v₀ ≡ 0 mod N excludes (7);
  - for M even, runs of u_i have even length and odd runs are impossible, since Mv_i increases by 2;
  - three residues give a contradiction for M ≥ 4;
  - M = 2 fails only at N = 3, which is excluded because e ≥ 2.
- (viii) T3 non-existence:
  - q odd: v ≥ 3 and L ≤ q < vq;
  - q even: P T(w) ≥ vq/2 > q/2 ≥ L′;
  - v = 1: by cor 6.3 or thm 6.6, depending on the parity of q/2.
- (ix) T3 uniqueness:
  - q odd: W = 2q, D ∈ [0, q], with a unique odd representative;
  - 4 \| q: direct;
  - q ≡ 2 mod 4: ā + q/2 is even and (q/2)(j² − j) ≡ 0;
  - D_J ∈ [−q/2, 0] has one odd representative;
  - the conclusion follows the paper's thm 12.4.

#### Programs and runs (all mine; the author's code was not used)

All runs used `ulimit -v 3000000` and at most 3 processes, and each run took under 10 min. Python ran with `-B`.

`exact_ab.cpp` is the exact test of A and B. A sum Σ ζ_n^{e_k} is zero if and only if Σ x^{e_k} ≡ 0 mod Φ_n in Z[x]. Φ_n is built as ∏(1 − x^d)^{μ(n/d)}, truncated at φ(n), and the program self-checks that x^n ≡ 1. The reduced vector is kept incrementally, so no floats are used.

For A:
- u ∈ {1, −1, another unit} and c ∈ {1, P−1};
- all starts A ∈ [−W/2, W/2) and all L ≤ PW;
- all b for small W, sampled b otherwise;
- prediction: PT(W) \| L.

For B:
- u ∈ {1, −1, another unit} for a ≥ 2, or three even u for a = 1;
- odd b;
- L ≤ 2W;
- prediction: W \| L or W \| D − d.

Coverage of the exact test:
- A: W ∈ {1, 3, 9, 27, 25, 125, 49, 45, 63, 75, 175, 225, 441, 1225} (odd), and W ∈ {2, 4, 8, 16, 32, 64, 18, 36, 72, 144, 288, 50, 100, 200, 108, 216, 90, 180, 360, 450, 900, 98, 196} (even).
- A uses P ∈ {3, 4, 5, 7, 8}. This includes W = 225 with P = 4, 7, 8 (two repeated odd primes) and W = 9 with P = 4 (the w = 9 base case).
- B: W ∈ {2, 4, 8, 16, 32, 64, 128, 18, 36, 72, 144, 50, 100, 200, 54, 108, 432, 90, 180, 360, 250, 300, 450, 900, 1800, 882, 1350, 210, 420, 630, 98, 196}.
- B includes 450, 900 and 1800 (3²·5²), 882 (3²·7²), 1350 (3³·5²), three-prime moduli, and 4 \| W and 8 \| W.
- Result: 83 configuration lines, 0 mismatches, rc = 0.

Other programs:
- `neg_control.cpp` is the same program with weakened predictions (A uses PW, and B drops the centre alternative). It reports hundreds of mismatches, which confirms the harness detects errors.
- `spot.py` evaluates two of those centre-case zeros independently in 50-digit mpmath. The magnitudes are about 1e-49, versus 1.0 for a non-zero neighbour.

`lemmas.py` holds the intermediate lemmas, which are the parts I judged most at risk. All are exact integer tests, normalised to A = 0 by translation (legitimate, since d ranges over all odd residues).

- T1, box lemma (7): N ∈ {3, 5, 7, 9, 25, 27, 49}, all j < p, and all u, v mod 2N with u + v odd. Whenever the support hypothesis holds, the conclusion holds.
  - The second alternative (p \| a₀, b₀ ≡ ±1) really occurs: 16, 64, 64 and 144 times for N = 9, 25, 27 and 49. So that branch of (7) is necessary, not vacuous.
  - Result: 0 failures.
- T2, one-prime core: W ∈ {6, 18, 50, 36, 100, 72, 216, 144, 196, 14, 40, 108, 288}, all W/p \| L < W and all even δ. Relation (3) on the allowed classes holds only when W \| δ (exactly p − 1 cases each). Result: 0 counterexamples.
- T3/T4, two-prime core: W ∈ {30, 60, 120, 90, 150, 180, 450, 900, 42, 70, 240, 480, 672, 540, 360, 2112, 126}, with W/p \| L and W/r \| δ, neither divisible by W.
  - K is never W/r-invariant on all allowed classes.
  - On the proof's explicit progression, the program asserted every congruence of (4), the range of i and i′, the allowed-class condition, and z ∉ {0, ±1}. It also asserted that K is not 2p-step invariant there.
  - Result: 0 failures.
- T5, Fourier maximum: B* = 2pr for 11 pairs (p, r). The unique maximum is at s = ±1, with a minimum margin of 9.7e-4. This is a floating-point margin check of an analytic inequality that is also proved by hand; it is not a zero test.

#### What I checked myself, what I ran, what I only read

- Re-derived by hand: every step in the table above.
- Ran: all of the programs listed above (times 04:00:33Z to 04:03:27Z).
- Only read: CRS Prop 3.2 and Thm 6.1 (as quoted in sec:crs), and the paper's cor 6.3, thm 6.6, thm 9.11 and thm 12.4. I checked that their hypotheses match the packet's use, but I did not re-prove them.
- Glanced at but not relied on: the author's check.log.

#### Files (sha256)

```
4d8f7b2f571ed52e42dde82b82caec1b753ee8fe4e98dcbe4d642f4f7eca879a  exact_ab.cpp
6cc02f7daed8f135445c66089a7c2c1d091ff4f34768aa1788e69111886b42ef  neg_control.cpp
0b5dbba372cc4b2da0fe7c2ed712fdc8c7ce5e42a1ebb82b6d315f4f22f97072  lemmas.py
ef3c822177362366d7c2733301a1c683d297290de14718b3ad2b41265a2e73a6  spot.py
afe462743dc1820d435f51d2783da6dd3cb0859a3d24f5e1524d0adb27443f4f  cfgA1.txt
9004ab5b2e0280b04d2327cea84818397f8304898c73e082ed5e0bc5703400ef  cfgA2.txt
d361ef0e546da42ca66fbd78b079aa61693c05a5b03038da015e8ee9f5455677  cfgB.txt
7bd8bd9f5728154c2da4fa410d6eda69c17fdc1c75213d26a210dbbe865dfe89  cfgA1.log
374273c2b40c5ec1db0309e4532f76c3fbd83f6ccd8c1af9a07eaa1bbd08091a  cfgA2.log
7fbe5aece755d7106721b70540260dabd081262429d2a3b60159c4c6a9f14915  cfgB.log
fdacbb5bd03d77051eda47cd1bb1dca629d3fa2283a8b114436c1e7730d84e4e  lemmas_box.log
bed43f2f46cbba8a218335950f96eee4a61fc70ed2b6bb5cf97d268c5c52bda8  lemmas_one.log
e3f3c7e2ba7d081e6a2d4edd10ba1dd9752e04135ac2ab0009933701e2647cee  lemmas_two.log
2dfcecfcc42e535c8297b57cf5826b2d41fdbff70463622bc4723ef020b78640  lemmas_max.log
b2e89b0ee611fabf8f66234225e2a9ca1457efe3c3d6471dc45bb4c86f13328c  spot.log
bf744c88001127b8f74d91124af4838b6e4e5e8fb5966ed9c73744128a05a5e6  neg_control.log
```
