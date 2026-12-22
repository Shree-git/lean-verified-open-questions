# Coordinator checks

Independent of the packet's code and of the referees' code. No packet file is read.

- `coord_bn.c`: exact B(n) for small odd n from first principles: every score sequence (Landau's theorem), subset-sum bitset, no pruning. Output: `coord_bn.log` (odd n from 3 to 23; the run at n = 23 visits 11,605,141,649 score sequences and gives B(23) = 63). `gcc -O2 -o coord_bn coord_bn.c && ./coord_bn 17` (n = 21 needs some minutes; n = 23 needs about one hour on one core).
- `coord_all.py` (Python 3 standard library; logs `coord_all.log` and `coord_all_O.log` for the default mode and `-O`; run it in this folder, it reads `coord_bn.log`; about 20 seconds):
  - A: the exact values of `coord_bn.log` against the formula (k^2 + C(n) - 1)/2.
  - B: for every odd n in [23, 200001], with D = C(n) - 3: D >= 0, k > 2D, 5k - 2D >= (D + 1)^2 and the parity C(n) - 1 = k (mod 2); the orders with k <= 4D are exactly 23, 29, 31, 33, 39, 41 and 71. C(n) is computed by two different exact methods (and by brute force for n <= 2001).
  - C: an independent implementation of the exhaustion for the seven residual orders: 324, 1,225, 3,721, 1,225, 3,721, 9,604 and 87,025 group summaries (106,845 in total), each excluded by a profile with 2Z < k - D.
  - D: the balancing lemma against brute force on all integer lists of length at most 6 with entries in [-3, 3] (10,724 cases), and that the balanced list attains the bound.
  - E: the structural lemmas on all 1,018 sorted integer lists of length 2k + 1 with entries in [-k, k] and sum 0 for k <= 4; for the 34 lists with mu >= 1: one or two breaks at gaps >= 2 mu, at most one on each side of zero, and the sign of every (k+1)-choice of the augmented list is determined by the block counts.
- Limit: parts B to E test the finite and arithmetic inputs of the proof. The general lower bound (k > 4D) rests on the written proof, which the coordinator and three referees read line by line.
