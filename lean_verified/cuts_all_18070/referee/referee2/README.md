# Referee 2 (Opus family): programs and logs

- `exact_par.cpp`: exact B(n) for odd n <= 23 by enumeration of every score sequence with no pruning (OpenMP). `logs/exact_par.log` has n = 21 and n = 23 (11,605,141,649 sequences, B(23) = 63).
- `ranges.cpp`: the parameter facts and the list of orders with k <= 4D for odd n in [23, 10^6] (`logs/ranges.log`).
- `residual_mine.py`: independent exhaustion of the residual summaries, with a brute-force validation of the balancing bound (`logs/residual_mine.log`).
- `residual_control.py`: negative control. With D replaced by C - 1 (a value that the construction attains) the same search leaves survivors, and the summary of the explicit construction is among them; with D = C - 3 it leaves none (`logs/residual_control.log`).
- `lemma_test.py SEED STEPS n1 n2 ...`: stress test of the gap and sign lemmas and of the order-statistic chain on real score sequences with k > 2d (orders in `ns_lemma.txt` and `ns_lemma2.txt`; outputs `logs/lemma_*.log`, `logs/lemma2_*.log`, totals in `logs/SUMMARY_lemma.txt`: 16,718 applicable states, 0 failures).
- `sym_check2.py <path to cone.json>`: independent SymPy replay of the packet's algebra certificates (`python3 sym_check2.py ../../code/cone.json`; `logs/sym_check2.log`).
- `own_tamper.sh <packet code folder>`: 12 own tamper tests on disposable copies; all rejected (`logs/own_tamper.log`).
- `logs/CHECK.log`: the referee's run of the packet's `CHECK.sh`.
