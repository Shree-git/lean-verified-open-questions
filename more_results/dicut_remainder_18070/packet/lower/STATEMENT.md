# Lower-side behaviour of the remainder R(k) (extension of item 236), version 2

Status: AI checks only; not Lean-verified. Full written proofs are in PROOF.md. Computations are in
code/, their outputs in logs/. Changes from version 1 are listed in REVISIONS.md.

## Setting

For an integer k >= 1 put N = 2k + 1, kappa = (k/4)^(1/3) (so 8 kappa^3 = N - 1), and

    E(k) = min over integers s, t >= 0 of  s^2 + t + |k - 2st - s - t|
         = min over integers s, t >= 0 of  s^2 + t + |N - (2s+1)(2t+1)| / 2,

    R(k) = E(k) - 3 kappa^2 + kappa.

Item 236 gives 2P(n) = k^2 + E(k) for n = 2k + 1, and proves -1/2 <= R(k) <= O(k^(2/7)).

Throughout, M(J) := 31 J^3 + 60 J^2 + 43 J + 12 for integers J >= 1.

## Theorem 1 (R(k) is at least of order k^(2/9) infinitely often)

Let J >= 1 and let m be an odd integer with m >= M(J). Put k = (m^3 + (2J+1)^3)/2 (an integer). Then
R(k) >= 6 J^2 + 3 J. (Theorem 4 below sharpens this to an exact value of E.)

## Theorem 4 (exact value of E on the family of Theorem 1)

Under the hypotheses of Theorem 1,

    E(k) = (3m^2 - 2m + 3)/4 + 9 J^2 + 2 J,

and, with eps = kappa - m/2 (which satisfies 0 < eps <= 1/(6m)),

    R(k) = 9 J^2 + 2 J + 3/4 - (3m - 1) eps - 3 eps^2,   so   9 J^2 + 2 J + 1/4 < R(k) < 9 J^2 + 2 J + 3/4.

Corollary 1. M(J) is even, so the least admissible odd m is m_J = M(J) + 1. Put k_J = (m_J^3 + (2J+1)^3)/2.
Then k_J is strictly increasing in J and, for every J >= 1,

    0.62 < R(k_J) - 9 J^2 - 2 J < 0.66,    R(k_J) > (3/8) k_J^(2/9),

and R(k_J) / k_J^(2/9) tends to 9 * 2^(2/9) / 31^(2/3) = 1.06389... as J -> infinity.

So R(k) >= c k^gamma holds for infinitely many k with gamma = 2/9 and c = 3/8. This is an infinitely-often
lower bound only; no claim is made that 2/9 is the true order of max R.

## Theorem 2 (sharp lower constant)

(i) For every k >= 1: R(k) > -1/3. (More precisely, R(k) >= -1/4 or R(k) > -1/3 - 1/(18 kappa + 6) + 1/(4 kappa + 4).)

(ii) For every odd m >= 3 put k = (m(m^2 - m + 1) - 1)/2. Then R(k) <= -1/3 + 13/(18 m).

(iii) Consequently inf over k >= 1 of R(k) = liminf over k -> infinity of R(k) = -1/3, and the infimum is not
attained. The constant -1/2 in item 236 is not sharp.

## Theorem 3 (next order of the lower side)

(i) For every k >= 108 (that is, kappa >= 3):

    kappa (R(k) + 1/3) >= 13/54 - 1/(432 (kappa - 1)) - 1/(4 (kappa + 1)).

(ii) For the family of Theorem 2(ii) (odd m >= 3):

    kappa (R(k) + 1/3) <= 13/54 + 1/(27 m) - 1/(81 m^2) + 2/(729 m^3).

(iii) Consequently liminf over k -> infinity of kappa (R(k) + 1/3) = 13/54, and on the family of Theorem 2(ii)
m (R(k) + 1/3) -> 13/27. This is a liminf statement only. Single values below 13/54 occur for small k;
for example kappa (R + 1/3) = 0.2373... at k = 1007 (logs/kscan.log).

## Theorem 5 (exact value of E on the family of Theorem 2(ii))

For every odd m >= 3 and k = (m(m^2 - m + 1) - 1)/2: E(k) = (3m^2 - 4m + 1)/4.

## Observations (computations, not theorems)

- No k with 1 <= k <= 2,000,000 has R(k) <= -1/3 (as Theorem 2(i) requires). The smallest value found is
  R = -0.3303022... at k = 1997278 (logs/minscan_*.log).
- Over 108 <= k <= 2,000,000 the smallest value of kappa (R + 1/3) is 0.23399... at k = 143; the ten smallest
  are listed in logs/kscan.log. All values satisfy Theorem 3(i).
- On family B (all odd m <= 200,001), m (R + 1/3) lies in [0.481482, 0.493485]; 13/27 = 0.481481...

## Heuristic (not proved)

A model that treats the residues of N modulo the d near N^(1/3) as random suggests that max over k <= K of
R(k) may be of order K^(2/9) times a power of log K. Nothing in this packet proves an upper bound of order
k^(2/9), and nothing proves a lower bound beyond order k^(2/9).
