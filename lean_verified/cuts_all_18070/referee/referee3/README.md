# Referee 3 (Opus family, blind to the other referees): programs and logs

- `brute_tournaments.cpp`: every labelled tournament of orders 3, 5, 7 (2,097,152 in total): B(T) from the definition against the score formula (`brute_tournaments.log`).
- `construction_check.py N`: the construction as explicit arc matrices for all minimizing pairs up to order N (`construction_check.log`: N = 201, 294 pairs). `construction_wide.py`: every valid pair for n <= 121 (7,283 pairs; run it in this folder, it loads `construction_check.py`).
- `exact_small.cpp`: exact B(n) by enumeration of all score sequences with a sound pruning bound (`./exact_small N [N0]`; `exact_small.log` for n = 3..21, `exact_23.log` for n = 23: 11,605,141,649 sequences, B(23) = 63).
- `scan4D.cpp`: the parameter facts and the list of orders with k <= 4D up to 10^6 (`scan4D.log`).
- `params_residual.py`: the residual exhaustion from the referee's own derivation (`params_residual.log`); `residual_negcontrol.py`: negative control at D' = C - 1 (`residual_negcontrol.log`).
- `search_counter.cpp N0 N1 MODE BUDGET`: searches for a counterexample (`search_S1.log`: exhaustive over balanced group summaries, n = 23..61; `search_S2.log`: local search seeded by the construction, n = 23..401). No counterexample.
- `mutate_forged.py <packet code folder> <work folder>`: four mutations of the packet, each with a forged manifest and forged pins, so that the mathematical layer of `CHECK.sh` has to reject them; all are rejected (`mutate_forged.log`).
- `check_replay.log`: the referee's run of the packet's `CHECK.sh`.
