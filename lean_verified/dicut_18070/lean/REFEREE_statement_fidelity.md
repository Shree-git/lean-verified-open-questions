# Fidelity check: lean/Challenge.lean against the Theorem and the source

AI checks only. Independent referee. Written 20 Dec 2026, 03:03Z–03:11Z (times from date -u).

- File checked: lean/Challenge.lean, sha256 8b0e611753b83e20859160f8c96ffd958693a0e4f9c05be5f3695a96391a4292. It was not edited.
- Compared against:
  - packet_v1.3/PROOF.md, section "Theorem";
  - the source e-print (arXiv 2612.18070v1, main.tex): lines 572–580 (definition of P(T)), 647 (definition of P(n)), 527 and 748 (definition of C_T(X)).

## Verdict

PASS WITH NOTES. The four theorems state exactly the Theorem of PROOF.md for every odd n = 2k + 1 ≥ 3, using the source's quantity. I found no junk value, no truncated subtraction and no vacuity. The one difference is that the Lean statements leave out the trivial case n = 1 (k = 0), which PROOF.md's "for every odd n" includes (Note 1).

## What I ran

fid/FidCheck.lean imports Challenge in the same Lean project, with `pp.coercions` and `pp.coercions.types` on. It does the following:

- `#print` of E, arcsFrom, cutValue, partitionNumber, minPartition and Tournament;
- `#check` of the four theorems;
- two `decide` examples on the cast behaviour in E;
- `#print axioms P_exact`.

It ran once, with exit code 0, no errors and a peak RSS of 6.67 GB. The output is in fid/FidCheck.log. I also read SANITY.lean and the build logs in lean/. I did not re-run them.

## Points checked

1. Tournament. `arc : Fin n → Fin n → Prop` with irrefl, asymm and total (for u ≠ v) is exactly an orientation of the complete graph on Fin n. Every unordered pair gets exactly one direction and there are no loops. Since the proof fields are Props, two structures with the same `arc` are equal, so there is no extra multiplicity (it would not matter for a minimum anyway).
2. arcsFrom and cutValue. arcsFrom is `Set.ncard` of {p : Fin n × Fin n | p.1 ∈ X ∧ p.2 ∈ Y ∧ arc p.1 p.2}. This is a subset of a finite type, so ncard is the true cardinality, with no junk 0. It counts each arc from X to Y once, which is e_T(X, Y). cutValue is `min (arcsFrom T X Xᶜ) (arcsFrom T Xᶜ X)`, where Xᶜ is the Finset complement in the Fintype Fin n, that is V ∖ X. This matches C_T(X) at source lines 527 and 748.
3. partitionNumber. It is `Finset.univ.powerset.sup (cutValue T)` in ℕ, with ⊥ = 0. The powerset is nonempty, so sup is the maximum over all X ⊆ V with no size restriction (source lines 574–576). X = ∅ and X = univ give cutValue 0, so they never raise the maximum.
4. minPartition. It is `sInf (Set.range (partitionNumber : Tournament n → ℕ))`, which matches source line 647. The range is nonempty for every n: SANITY.lean proves `tournament_nonempty` (the transitive tournament), with axioms propext, Classical.choice and Quot.sound only. So the sInf is a true minimum, not the junk value 0.
5. E. It is the sInf of a set that is nonempty (SANITY `E_set_nonempty`, s = t = 0), so the infimum is attained (SANITY `E_attained`).
   - The elaborated term is `((↑k : ℤ) - 2 * (↑s : ℤ) * (↑t : ℤ) - (↑s : ℤ) - (↑t : ℤ)).natAbs`. All of s, t and k are cast to ℤ before multiplication and subtraction, so there is no truncated natural subtraction.
   - Check by `decide`: at k = s = t = 1 the set contains 5 = 1 + 1 + |1 − 2 − 1 − 1|. With truncated ℕ subtraction the value would be 2.
   - The s ranges over ℕ, which matches "integers s, t ≥ 0" in PROOF.md line 10, and s² + t is in ℕ.
6. Order and hypotheses. Every theorem uses `Tournament (2 * k + 1)` or `minPartition (2 * k + 1)` with an explicit k and hypothesis 1 ≤ k. That is n = 2k + 1 ≥ 3. The implicit `{n}` of the definitions is fixed by the explicit argument in each statement, as `#check` shows.
7. Exact and literal forms. P_exact, `2 * minPartition (2k+1) = k² + E k`, is the Theorem without division and also asserts that k² + E is even. P_exact_literal, `minPartition (2k+1) = (k² + E k)/2` with ℕ division, follows from P_exact and is the literal statement. P_upper (∃ T, 2·P(T) ≤ k² + E) and P_lower (∀ T, k² + E ≤ 2·P(T)) together are equivalent to P_exact, given that the range in point 4 is nonempty. None of the four is weaker than the prose. P_exact_literal alone loses the parity statement, but P_exact keeps it.
8. Vacuity and weakness. I found none.
   - The hypotheses are satisfiable (1 ≤ k), and the types are inhabited (point 4).
   - Tournament n lives in Type, so there is no universe issue.
   - A Prop-valued arc without decidability is harmless, because the definitions are noncomputable and classical, and ncard needs no decidability.
   - P_exact currently depends on sorryAx, as expected for a challenge file with four sorry warnings.

## Notes

- Note 1: PROOF.md states the Theorem "for every odd n = 2k + 1", which includes n = 1. The Lean file requires 1 ≤ k. The case k = 0 is trivially true (P(1) = 0 and E(0) = 0), and the source defines P(n) for every positive integer n. So the Lean statement leaves out only this trivial case. Either drop `hk` or say "n ≥ 3" in the prose; both are cosmetic.
- Note 2: the module docstring says the statement is for n = 2k + 1 ≥ 3, which matches the Lean code. PROOF.md's alternative form of E (the min over s ≤ k of s² + q_s + min(r_s, 2s+2−r_s)) is not used in Lean. The Lean E is the literal form of PROOF.md line 10. The equivalence of the two forms (best t is q_s or q_s + 1) I checked by hand, but that is not part of this fidelity question.
