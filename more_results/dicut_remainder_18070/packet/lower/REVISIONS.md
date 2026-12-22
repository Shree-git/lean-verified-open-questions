# Revisions

AI checks only; not Lean-verified.

## Version 2 (this folder)

Version 1 files are kept unchanged in the parent folder. Every new claim was re-derived and given a full
proof here; the symbolic steps are in code/algebra2.py and the computations in code/exact.py.

1. Theorem 2(i) strengthened to R(k) > -1/3 for every k >= 1, by keeping the term 1/(4x) in inequality (*).
   Theorem 2(iii) now says inf R = liminf R = -1/3, not attained. The open question of version 1 is removed,
   and the irrationality argument of version 1 is no longer needed and was dropped.
2. New Theorem 3: kappa (R(k) + 1/3) >= 13/54 - 1/(432(kappa - 1)) - 1/(4(kappa + 1)) for kappa >= 3, and
   kappa (R + 1/3) <= 13/54 + O(1/m) on the family of Theorem 2(ii). Hence liminf kappa (R + 1/3) = 13/54 and
   m (R + 1/3) -> 13/27 on that family. This is a liminf only; for example k = 143 gives 0.23399.
3. New Theorem 4: on the family of Theorem 1, E = (3m^2 - 2m + 3)/4 + 9J^2 + 2J exactly, so
   9J^2 + 2J + 1/4 < R < 9J^2 + 2J + 3/4. Corollary 1 now gives 0.62 < R(k_J) - 9J^2 - 2J < 0.66 on the least
   odd m, R(k_J) > (3/8) k_J^(2/9) (was 1/4), and the limit 9 * 2^(2/9)/31^(2/3) = 1.0639 of R/k^(2/9)
   (was the lower bound 0.709). The version 1 corollary bound is kept as a remark after Lemma 5.
4. New Theorem 5: on the family of Theorem 2(ii), E = (3m^2 - 4m + 1)/4 exactly.
5. Wording: "the exponent 2/9 is proved" is now "an infinitely-often lower bound with exponent 2/9"; the
   220 cross-checks are a total over both families; family.py prints 12 decimal places (header corrected);
   emin.two_E documents that its list of minimising s may omit ties (the value is exact).
6. New files: code/algebra2.py, code/exact.py, logs/algebra2.*, logs/exactA.*, logs/exactB.*, logs/kscan.*.

The stronger statements in items 1 to 4 were proposed in a referee report on version 1.
