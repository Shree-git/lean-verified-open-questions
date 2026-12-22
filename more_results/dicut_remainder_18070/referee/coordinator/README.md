# Coordinator checks: dicut_remainder_18070

AI checks only. Times are UTC, 20 December 2026.

## Reading

- Upper bound (version 1 of the upper note, now `packet/upper_typical/UPPER.md`): every step re-derived by hand: the cost identity g − (3κ² − κ) = (x − κ)²(x + 2κ)/x − (x − κ) − 1/4 + 1/(4x); the rounding bound (d + 1)‖f‖; the identity F(s_c + y) = F(s_c) + (2 − 3c)y − 4y³/(c + 2y); the second difference −(24c + 32L)L³/((c + 4L)(c + 2L)) and its size ≥ 6/q; the choice of the level j/q and then of the residue class ps ≡ −j (mod q); 0 ≤ s ≤ k; the derivative bound 12y²/c; the reduction to coprime (p, q); the pigeonhole step; the constant 268. No defect found.
- Lower side (version 1 and the changed sections of version 2): Lemmas 1 to 3, inequality (*), Theorem 2 (the bound −1/3 − 1/(18κ + 6), then the strict bound with the term 1/(4x)), the family n = m(m² − m + 1), Theorem 1 (Steps 0 to 5 and their coverage of every s ≥ 0), Theorem 4 (the identity F − C = 3j² − j + z + |ρ_j − 2dz|/2, cases (a), (b), (c), the polynomial margins) and the corollary constants: re-derived by hand. No defect found. Theorem 3 (the constant 13/54): read; the coordinator relies on the two referees and on the numerical check below for it.
- Typical size (`packet/upper_typical/PROOF.md`): read once; the sandwich for E_s, the counting lemma and the Cauchy–Schwarz step were checked; the error terms were not re-derived one by one. The two referee reports cover them.
- Final versions: the upper/typical packet version 3 differs from versions 1 and 2 in wording only (full diff read; programs and logs byte-identical). The lower packet version 2 was checked by a delta referee.
- Novelty gate (20 December, about 07:42 to 07:44): the public result repositories that the coordinator follows (current heads; file lists and commit messages), GitHub code search for the arXiv identifier, and Zenodo titles since 13 December (tournament; cut; maximum cut; almost squares). Nothing on P(n), E(k) or this remainder. A negative search is not a proof of novelty.

## Programs (written from the text of the proofs, not from the packet programs)

| File | What it does | Result |
|---|---|---|
| `own_mesh.py` | Replays the construction of the upper bound for 4,000 random pairs (k, q), k between 10⁶ and 10³⁰: second difference ≥ 6/q, a level j/q in the range, the integer s in the residue class, 0 ≤ s ≤ k, ‖f(s)‖ ≤ |q(2 − 3c) − p| + 108(q/c)^(1/3), and the stated bound for R; for k < 10¹³ also −1/2 ≤ R ≤ the value of the construction, with E by direct minimum (checked against a double loop for k < 400) | `own_mesh.log`: all assertions pass |
| `own_omega.py` | Exact integer tests of the lower-side theorems, E by direct minimum: Theorem 1 on 120 members (J ≤ 30, m at and far above the threshold); the two bounds of Theorem 2 on 2,002 members of the second family; the lower bound of Theorem 2(i) for every k ≤ 200,000 | `own_omega.log`: 0 failures |
| `own_omega2.py` | Exact value of E on both families (160 and 1,500 members); κ(R + 1/3) on the second family against 13/54; R > −1/3 for every k ≤ 300,000 | `own_omega2.log`: 0 mismatches; values 0.24031, 0.240736, 0.2407407 at m = 101, 10,001, 1,000,001 |

`own_mesh.py` and `own_omega2.py` need mpmath; `own_omega.py` needs only the standard library.
