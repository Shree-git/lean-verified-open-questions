# Packet v1.3: P(n) of tournaments, odd n

AI checks only; not Lean-verified. The author (an AI system), 20 Dec 2026.

Contents
- PROOF.md: version v1.3 (changes R1–R11 in REVISIONS.md), self-contained (Appendix A: Lemma A; Appendix B: balancing lemma). New in v1.2: Theorem F (θ_k → 0, so the n^{1/3} coefficient of P(n) is −1/4).
- STATEMENT.md: v1.0 with the status line updated and internal references replaced by the public folder name.
- REVISIONS.md: the changes from v1.0, a note on even n and a Lean plan.
- code/: sources and outputs only (no binaries). CHECK.log: what was run and when. SHA256SUMS: hashes of every other file.

Replay (from code/; Python 3; theta_table.py and lemma_check.py need mpmath, every other script uses the standard library only; g++ with -std=c++17)

| check | command | expected |
|---|---|---|
| numeric hypotheses (N0)–(N6), repaired order | `python conds5.py 101 20000` and `python conds5.py 20001 33000` | fails 0 (skipped (k,s) 10008 and 6180; N2_fallback_k 0) |
| summary exhaustion 2 ≤ k ≤ 100 | `g++ -O2 -o exhaust exhaust.cpp && ./exhaust 1 100` | left=0 on every line (exhaust100.out) |
| upper construction, odd n ≤ 201 | `python verify_upper.py 3 201` | 100 lines OK (upper201.out) |
| asymptotic numerics (not a proof) | `python asym2.py 10000 100000` | θ ∈ [−0.0221, 0.9910] (asym2.out) |
| θ_k per decade (not a proof; needs mpmath) | `python theta_table.py 4 31 200` | sample max θ falls from 0.93 to 0.0022 (theta_table.out) |
| Theorem F construction replay (not a proof; needs mpmath) | `python lemma_check.py 17 41 20` | all 480 samples OK, max u·θ 13.62 < 14.7045 (lemma_check.out) |
| arc-level brute force n ≤ 7 and the n = 25 witness | `g++ -O2 -o arc arc.cpp && ./arc all`; `grep '^25 ' pn25.out > w25.txt && python realize.py w25.txt \| ./arc one` | minP 1, 3, 6 for n = 3, 5, 7; P(T)=75 (arc.out) |
| score-level brute force n ≤ 25 | `g++ -O2 -o pn pn.cpp && ./pn 21 1`, `./pn 23 23`, `./pn 25 25` | P = 1,3,6,…,63,75 (pn21.out, pn23.out, pn25.out; not rerun for v1.1, n = 25 takes hours) |

conds5.py fails for 56 values of 2 ≤ k ≤ 100 (mostly (N0)); that range is covered by the exhaustion. Programs check numeric hypotheses and finite cases only; the lemmas are prose (PROOF.md).
