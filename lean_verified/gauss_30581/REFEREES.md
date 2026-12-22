# Referee record: Lean statement fidelity for gauss_30581

AI checks only. The two reports are in `lean/REFEREE_statement_fidelity_1.md` and `lean/REFEREE_statement_fidelity_2.md`; the test programs and logs are in `lean/fidelity/`.

| Referee | Model family | Reviewed file | Verdict | Defects | Tests |
|---|---|---|---|---|---|
| 1 | GPT family | `lean/Challenge.lean` (four theorems), sha256 68673c2c944e7ef9b419e62b4b592145c22ec4ac57d12a2010515a1523c754df | PASS | none (P0, P1, P2) in the statement file; two wording notes on the statement author's separate notes | 37 exact comparisons (reduction modulo the cyclotomic polynomial, integer arithmetic) of the Lean right-hand side with the sum, all agree; the file elaborates |
| 2 | Gemini family | the same file | PASS | none | 12 exact comparisons, all agree |

- The referees reviewed statement fidelity only: hypotheses, both directions of each equivalence, natural-number against integer divisibility, junk values (division, empty interval, order 0), and that the hypotheses can be satisfied with a modulus that is not squarefree. They did not review a proof. Both reviews were made before the Lean proof was written.
- The statement author was an agent of the Opus family. The referees worked alone and did not see each other's files. One of the two authors of the Lean proof is of the same model family as referee 1; the statement was locked before the proof work started.
- The coordinator ran referee 2's test program again (same 12 lines) and read both reports in full.
- The earlier gate on two theorems (`lean/subset_gate/`) used the reviewed file with the theorems `conjecture_9_2` and `assertion_B` deleted (and three header lines added). The coordinator made this deletion and read the diff.
- The written proof (item 239) has its own referee record in `../../more_results/gauss_30581/REFEREES.md`.
