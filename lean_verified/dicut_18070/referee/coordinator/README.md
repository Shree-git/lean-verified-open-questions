# Coordinator checks: dicut_18070

AI checks only. Times are UTC, 20 December 2026.

## Reading

- Version 1.0 of PROOF.md: every section re-derived by hand (reduction, upper construction for both signs, Lemmas B to E, the Conclusion, the analytic range k ≥ 32,000, the bound Z of the exhaustion, the asymptotic bounds). Lemma A was compared with the two sections of `../../../../lean_verified/cuts_all_18070/NOTE.md` that it uses; they need only D ≥ 0, k ≥ 2D + 1 and the hypothesis at sizes k and k + 1.
- Found in this reading: k ≥ 4D must be stated (it is what lets Lemmas B and D apply to the actual b); a rounding slip (2.4104 written as 2.41); two range remarks. NOT found in this reading: the false "no limit" sentence of the Corollary and the order defect of Section 6. The referees found both (`../../REFEREES.md`).
- The source: the arXiv e-print of 2612.18070v1 (`main.tex`), lines 572 to 580 (definitions), 630 to 648 (Theorems 4 and 5), 658 to 660 (table), 674 (the open sentence), 949 to 953 (Lemma 15). The definitions and quotations in STATEMENT.md are exact. On 20 December the arXiv record was still version 1.
- Referee 3's appendix (convergence by exponential sums): every step re-derived; no error found.
- Version 1.2, Theorem F: every step and constant re-derived by hand ((F1), (F2), the rational slope, the march A_t, (M1), (M2), the constants e₀, q₁, l₁, y₁ and the final bound); no error found. Sections 1 to 7 and the appendices: full diff against version 1.0 read.
- Version 1.3: word-level diff against version 1.2 read (wording only; `code/` byte-identical).

## Programs (written from the text of the proof, not from the packet's programs)

| File | What it does | Result |
|---|---|---|
| `conds_own.cpp` | Numeric hypotheses of Section 6 in the repaired order, exact integer arithmetic, EVERY integer b in [0, b*] and both end points of l, with k ≥ 4D and the Lemma B conditions before each skip | `conds_own.log`: no failure for 86 ≤ k ≤ 34,000 (the last failure is k = 85, which is in the exhaustion range) |
| `exhaust_own.cpp` | The summary exhaustion of Section 7 | `exhaust_own.log`: left = 0 for every 2 ≤ k ≤ 100; the tuple counts are equal to the packet's |
| the same with D = E in place of D = E − 2 | A power test: the true optimum must survive | `exhaust_mutation.log`: survivors exist (for example 228 at k = 45) |
| `upper_own.py` | Builds the tournaments of Section 2 at arc level; P(T) by a subset-sum table over all sizes; for n ≤ 15 also by brute force over all vertex subsets | `upper_own.log`: 2P(T) = k² + E for every valid minimizer, odd n ≤ 141 (117 constructions, 29 with the negative sign); the inequality for all valid (s, t), n ≤ 13 |
| `theta_own.py` | Exact E(k) for random k per decade (the window of s is checked against a full scan for k < 2·10⁶) | `theta_own.log`: the sample maximum of θ falls from 0.93 (k ≈ 10⁵) to 0.016 (k ≈ 10²¹). Not a proof |

Compile the C++ files with `g++ -O2`; arguments are `lo hi`. `upper_own.py lo hi min|all`. `theta_own.py 400`.

## Reruns

- Packet programs, version 1.2 (identical in 1.3): `conds5.py` on both ranges, `exhaust.cpp`, `verify_upper.py`, `lemma_check.py`, `theta_table.py`: the outputs are equal to the packet's outputs (the last two need mpmath).
- Referee 2's `check_noncircular.py`: fails 0, 16,188 skipped pairs, as in its report.

## Search for the same result in public (before the commit)

- Public repositories of AI proof projects (trees refreshed and searched on 20 December, 02:14 to 02:20 and head deltas read at 02:48): one of them (FlareZ123/sniper) has the BISECTION problem of this paper (B(n); see `PARALLEL_WORK.md`, items 186, 190, 191). No repository has a statement on P(n) (unrestricted partitions).
- Zenodo titles through the DataCite API, created from 13 December: 56 titles with "tournament(s)" and 43 titles with "dicut", "bisection", "max-cut" or "maximum cut(s)", all read at 02:18 and again at 02:48: none is on cuts of tournaments. A description search for the arXiv number and for the title gave 0 records.
- GitHub code and issue search for the arXiv number: only feed and index files and the author's home page.
- arXiv: no later paper found by a search for tournament with cut, bisection or dicut.
- A search that finds nothing is not a proof that no such work exists.
