# Gauss sum statement fidelity

**PASS.** All four Lean statements express the written criteria without weakening. This concerns statement fidelity only, not the written proof or the truth of the conjectures.

Reviewed: lean/Challenge.lean  
SHA-256: 68673c2c944e7ef9b419e62b4b592145c22ec4ac57d12a2010515a1523c754df

Comparison: [Pulido Iniesta, arXiv 2612.30581v1](https://arxiv.org/abs/2612.30581v1), supplied TeX lines 86, 160–175, 643–647 and 1341–1347; (written proof packet) INDEX.md lines 7–12 and PROOF.md lines 5–25. Fidelity.lean starts with the identical 105 lines (hash rechecked), followed only by display and type queries. Lean exited 0 with the four expected sorry warnings; see lean.log.

## Defects by severity

- P0: none. No wrong or vacuous statement found.
- P1: none. No written case is excluded.
- P2: none in Challenge.lean. In the separate lean_draft/NOTES.md only, lines 10–11 use TeX label numbers as printed numbers (use Conjectures 9.1 and 9.2, referring to the theorem by label thm:9.11). Line 24 says both sides are even modulo 2; actually ud+b and n are both odd. Their difference is even. Neither issue affects the Lean file.

## Checks

In all four declarations, e is exp(2πix). The bounded interval's integer points are exactly the integers in [k₀,k₀+L), and every such block occurs. The last point for L>0 is k₀+L−1; dcentre computes D=2k₀+L−1 in ℤ, without truncated subtraction. At L=0 the extension of D is harmless: the sum is empty, 0 is even, and each length divisor divides 0. Positive natural divisors of natural lengths give the same answers after casting both to ℤ. The displayed equivalences below are Lean Iff, not implications.

| Declaration | Brief check | Result and evidence |
|---|---|---|
| conjecture_9_1 | 1 | Pass. Positive coprime a,q; signed u reduced against v≥2; odd coprime part w; excludes exactly v=2 with q odd. Sgeneral imposes no magnitude limit. |
| 9.1 | 2 | Pass. Phase (ak²+(u/v)k)/q; zero iff vq ∣ L in ℕ. |
| 9.1 | 3 | Pass. Real division after casts; q,v positive. w ∣ q with q positive ensures w positive and q/w exact. w=1 and q=1 allowed. |
| 9.1 | 4 | Pass. Cases 1–3 include w=9, both outcomes and q sharing a prime with v. |
| 9.1 | 5 | Pass. The prime-power argument below fixes w; replacing u by −u preserves the gcd and accounts for either sign. |
| 9.1 | 6 | Not applicable: no d. |
| 9.1 | 7 | Pass. Cases 1–7. |
| conjecture_9_2 | 1 | Pass. Odd w, gcd(a,w)=1, no squarefree condition. Signed a includes positive representatives and gives no extra restriction; adding multiples of w preserves the phase modulo 1. |
| 9.2 | 2 | Pass. Sum of e(ak²/w)(−1)^k vanishes iff Even L and (w ∣ L or w ∣ D), both divisibilities in ℤ. |
| 9.2 | 3 | Pass. Odd natural w is positive; w=1 reduces to alternating signs. Integer powers of nonzero −1 are defined for negative k. L=0 extends the nonempty centre convention. |
| 9.2 | 4 | Pass. Cases 8–11 give w=9, both outcomes and both routes to vanishing. |
| 9.2 | 5 | Not applicable: w is the modulus itself. |
| 9.2 | 6 | Not applicable: no d. |
| 9.2 | 7 | Pass. Cases 8–14. |
| assertion_A | 1 | Pass. W=2^s n, s natural, n odd positive; u,b integers, gcd(u,W)=1; complex θ of exact order P≥3 coprime to W. |
| A | 2 | Pass. Sum of θ^k e((uk²+bk)/W) vanishes iff PT(W) ∣ L in ℕ. T=W/2 precisely for s=1 and odd b, or s≥2 and even b; otherwise W. |
| A | 3 | Pass. W positive; halving only for even W. At s=0, T=W, including W=n=1. orderOf θ=P excludes order 0; θ^P=1 excludes θ=0 and makes negative powers valid. |
| A | 4 | Pass. Cases 15–16 use W=9; 19–22 distinguish half from full periods in both even branches. |
| A | 5 | Not applicable: no q splitting. |
| A | 6 | Not applicable: no d. |
| A | 7 | Pass. Cases 15–26. |
| assertion_B | 1 | Pass. Same W decomposition; odd b and either s≥2 with gcd(u,W)=1 or s=1 with even u and gcd(u,n)=1. No unit condition modulo W in the latter case. |
| B | 2 | Pass. Twist 1 is 1 at every integer exponent. Zero iff W ∣ L or W ∣ D−d in ℤ. Congruence uses ud+b−W/2, not its opposite shift in D. |
| B | 3 | Pass. W positive even, W/2 exact before casting, subtraction signed. s=0 and W=1 excluded as written; n=1 valid even with W=2 and u=0. |
| B | 4 | Pass. Cases 27–33 use W=18 and 36 with both outcomes in each branch. |
| B | 5 | Not applicable: no q splitting. |
| B | 6 | Pass. Exactly one odd residue exists; every integer representative gives the same test, as shown below. |
| B | 7 | Pass. Cases 27–37. |

For 9.1, any prime dividing v is absent from w by coprimality. For every other prime, the quotient condition forces its exponent in q/w to be zero, hence its full exponent in q occurs in w. Conversely the product of these full powers satisfies all three conditions, including for the empty product. This is exactly eq:Pw.

For B with s≥2, u is invertible modulo W and W/2−b is odd. The unique solution is odd since u is odd and W even. With s=1, solve ud ≡ −b modulo n using gcd(u,n)=1. Its two lifts modulo 2n differ by odd n, so exactly one is odd. Both satisfy ud+b ≡ n modulo 2 automatically, hence the congruence modulo n gives the required congruence modulo 2n. For n=1 the two lifts are simply 0 and 1 modulo 2. In either branch odd representatives differ by multiples of W, leaving W ∣ D−d unchanged. Universal quantification therefore neither weakens the criterion nor presupposes an impossible input.

## Exact computation

Run `python3 -B exact.py` here; exact.log records the results. For each row the script checks the hypotheses and counts phase exponents modulo N as polynomial coefficients. It constructs Φ_N recursively from x^N−1 by exact monic division and reduces the polynomial modulo Φ_N. The sum is zero exactly when this remainder is zero, since Φ_N is the minimal polynomial of e(1/N). The witness is the first nonzero remainder coefficient (degree, value), or None. No floating point arithmetic was used.

- 9.1: (a,q,u,v,w), N=vq, exponent avk²+uk.
- 9.2: (w,a), N=2w, exponent 2ak²+wk.
- A: (s,n,u,b,P,h), θ=e(h/P), N=PW, exponent P(uk²+bk)+Whk.
- B: (s,n,u,b,d), N=W, exponent uk²+bk.

All 37 comparisons agreed. Extra finite checks found the correct unique w for 2,280 pairs and a unique odd d class for 2,970 admissible tuples. These finite checks are not proofs of the four statements.

| # | Claim | Parameters | k₀ | L | N | RHS | Sum zero | Witness |
|---:|---|---|---:|---:|---:|---|---|---|
| 1 | 9.1 | (1, 9, 1, 4, 9) | -2 | 36 | 36 | True | True | None |
| 2 | 9.1 | (1, 9, -1, 4, 9) | -2 | 35 | 36 | False | False | (3, -1) |
| 3 | 9.1 | (5, 18, -3, 2, 9) | -11 | 36 | 36 | True | True | None |
| 4 | 9.1 | (3, 4, 1, 2, 1) | -7 | 1 | 8 | False | False | (3, -1) |
| 5 | 9.1 | (1, 1, -1, 3, 1) | 0 | 3 | 3 | True | True | None |
| 6 | 9.1 | (1, 9, 1, 4, 9) | 2 | 0 | 36 | True | True | None |
| 7 | 9.1 | (1, 9, 1, 4, 9) | -5 | 72 | 36 | True | True | None |
| 8 | 9.2 | (9, -2) | -5 | 2 | 18 | True | True | None |
| 9 | 9.2 | (9, -2) | -4 | 2 | 18 | False | False | (0, -1) |
| 10 | 9.2 | (9, 1) | -2 | 9 | 18 | False | False | (0, 1) |
| 11 | 9.2 | (9, 1) | 0 | 18 | 18 | True | True | None |
| 12 | 9.2 | (1, 0) | -1 | 1 | 2 | False | False | (0, -1) |
| 13 | 9.2 | (1, 0) | -3 | 2 | 2 | True | True | None |
| 14 | 9.2 | (9, 1) | -1 | 0 | 18 | True | True | None |
| 15 | A | (0, 9, -1, -4, 4, 3) | -11 | 36 | 36 | True | True | None |
| 16 | A | (0, 9, -1, -4, 4, 3) | -11 | 18 | 36 | False | False | (0, 4) |
| 17 | A | (0, 1, 0, -7, 3, 2) | -3 | 3 | 3 | True | True | None |
| 18 | A | (0, 1, 0, -7, 3, 2) | -3 | 1 | 3 | False | False | (0, 1) |
| 19 | A | (1, 9, 1, 3, 5, 1) | -2 | 45 | 90 | True | True | None |
| 20 | A | (1, 9, 1, 2, 5, 1) | -2 | 45 | 90 | False | False | (0, -4) |
| 21 | A | (2, 9, 1, 2, 5, 2) | -3 | 90 | 180 | True | True | None |
| 22 | A | (2, 9, 1, 3, 5, 2) | -3 | 90 | 180 | False | False | (0, -2) |
| 23 | A | (1, 1, -1, 1, 3, 1) | -2 | 3 | 6 | True | True | None |
| 24 | A | (1, 1, -1, 0, 3, 1) | -2 | 3 | 6 | False | False | (1, 2) |
| 25 | A | (3, 1, 1, -2, 3, 1) | -2 | 12 | 24 | True | True | None |
| 26 | A | (0, 9, -1, -4, 4, 3) | -9 | 0 | 36 | True | True | None |
| 27 | B | (1, 9, 2, 3, 3) | -8 | 2 | 18 | True | True | None |
| 28 | B | (1, 9, 2, 3, -15) | -8 | 2 | 18 | True | True | None |
| 29 | B | (1, 9, 2, 3, 3) | 0 | 2 | 18 | False | False | (0, 1) |
| 30 | B | (1, 9, 2, 3, 3) | -4 | 18 | 18 | True | True | None |
| 31 | B | (2, 9, -1, 1, 19) | -9 | 2 | 36 | True | True | None |
| 32 | B | (2, 9, -1, 1, -17) | -9 | 2 | 36 | True | True | None |
| 33 | B | (2, 9, -1, 1, 19) | 0 | 2 | 36 | False | False | (0, 2) |
| 34 | B | (1, 1, 0, -1, -3) | -5 | 2 | 2 | True | True | None |
| 35 | B | (1, 1, 0, -1, 1) | -5 | 1 | 2 | False | False | (0, -1) |
| 36 | B | (2, 1, 1, 1, 1) | 0 | 2 | 4 | True | True | None |
| 37 | B | (2, 9, -1, 1, 19) | 0 | 0 | 36 | True | True | None |
