# Corrections

## 22 December 2026: numbers of the cited lemmas of the source paper

The files of this folder cited three lemmas of the source paper (arXiv 2612.18070, version 1) with wrong numbers. The line numbers of the source TeX and the mathematical content were correct. A referee of a later paper draft found the error; the coordinator confirmed it with a count of the shared theorem counter of the source TeX.

| Object in the source (TeX line, label) | Cited before as | Correct number |
|---|---|---|
| The tournament T(s, t, l) (line 834, `lemma:construction_T(s,t,ell)`) | Lemma 15 | Lemma 14 |
| The bounds for T(s, t, l); part (ii) is the bound for P (line 945, `lemma:general_construction`) | Lemma 16 | Lemma 15 |
| The lower bound for odd order, n >= n_0 (line 1845, `lem:lowerbound_odd_partition`) | Lemma 21 | Lemma 24 |

Changed files: `INDEX.md`, `packet/STATEMENT.md`, `packet/PROOF.md`, `packet/SHA256SUMS` (the two changed lines), `referee/coordinator/README.md`. Not changed: `REFEREES.md` (a referee report there says "Lemma 16" for the same lemma; read it as Lemma 15), the Lean files, the programs. No statement and no proof step changed. Version 1.0 of the public repository (Zenodo DOI 10.5281/zenodo.25519301) has the old numbers.
