# Lean-verified answers to open questions: Gauss sums and tournament cuts

Status: **not peer reviewed. No human specialist has read these proofs.** A multi-agent AI system (models from three families: Claude, Gemini, GPT) wrote the proofs and the Lean code. The checks are AI reviews, the author's replay of each check, and the Lean 4 kernel. No priority claim is made.

Author and operator of the system: Shreedhar Pandey.

## Results

Each statement below is a theorem of a locked Lean 4 statement file (`lean/Challenge.lean`) that AI referees compared with the source paper before the proof was written. Each Lean proof passed a strict gate: clean build, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), statement comparison, and independent kernels.

| Folder | Source | Result | Lean theorems |
|---|---|---|---|
| [`lean_verified/gauss_30581`](lean_verified/gauss_30581/INDEX.md) | A. Pulido Iniesta, [arXiv 2612.30581](https://arxiv.org/abs/2612.30581) (v1), Section 9 | Conjectures 9.1 and 9.2 are true for every modulus (the source proves them for squarefree moduli): exact conditions for an incomplete quadratic Gauss sum with a rational linear term to be zero. Two more general statements A and B. | `conjecture_9_1`, `conjecture_9_2`, `assertion_A`, `assertion_B` |
| [`lean_verified/dicut_18070`](lean_verified/dicut_18070/INDEX.md) | K. Kawarabayashi, L. Picasarri-Arrieta, C. Zu, [arXiv 2612.18070](https://arxiv.org/abs/2612.18070) (v1) | Exact partition max-cut number of tournaments for every odd n = 2k + 1: 2·P(n) = k² + E(k), where E(k) is the minimum over integers s, t ≥ 0 of s² + t + \|k − 2st − s − t\|. | `P_exact`, `P_exact_literal`, `P_upper`, `P_lower` |
| [`lean_verified/dicut_fourth_18070`](lean_verified/dicut_fourth_18070/INDEX.md) | the same paper ("tighten the fourth-order term") | For odd n: P(n) = n²/8 − n/4 + (3/8)n^(2/3) − (1/4)n^(1/3) + O(n^(1/4)), with explicit two-sided bounds. | `E_gt`, `E_le`, `P_fourth_order_lower`, `P_fourth_order_upper` |
| [`lean_verified/cuts_all_18070`](lean_verified/cuts_all_18070/INDEX.md) | the same paper | Exact bisection number B(n) for every odd n ≥ 3. Included because the proof of P(n) refers to it. Independent public work has the same formula for odd n ≥ 20,001: see [`PARALLEL_WORK.md`](PARALLEL_WORK.md). | `T_exact_literal` and six more |

Written proofs that are not (or not fully) in Lean:

| Folder | Contents |
|---|---|
| [`more_results/gauss_30581`](more_results/gauss_30581/INDEX.md) | Human-readable proof of the Gauss-sum statements. Also Conjecture 6.2 of Chamizo, Raboso and Santillán ([arXiv 2409.06058](https://arxiv.org/abs/2409.06058)) for every q, conditional on results of the two source papers. The conditional statement is not in Lean. |
| [`more_results/dicut_remainder_18070`](more_results/dicut_remainder_18070/INDEX.md) | The remainder after the fourth-order term of P(n): sharp lower constant, large values of order k^(2/9), typical size. The worst-case exponent is between 2/9 and 1/4 and is not determined. Only the two-sided bounds of `dicut_fourth_18070` are in Lean. |

## Papers

Each paper is a human-readable account of one result, with a section on the formal verification and a section on the use of AI tools. Not peer reviewed; an AI referee from a different model family read each paper against the proof files and the Lean statement files.

| Folder | Paper | Pages |
|---|---|---|
| [`papers/gauss_30581`](papers/gauss_30581/paper.pdf) | Vanishing of incomplete quadratic Gauss sums with a rational linear term: the non-squarefree case | 21 |
| [`papers/dicut_18070`](papers/dicut_18070/paper.pdf) | The partition max-cut number of tournaments of odd order: an exact formula and the fourth-order term | 14 |

Each folder has `paper.tex` (amsart) and `paper.pdf`.

## How to check a Lean proof

- Lean 4.35.0 (`lean-toolchain` in each project) and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`).
- The project of each result is in `lean_verified/<folder>/lean/proof/`. Build instructions and a module map are in `lean_verified/<folder>/lean/PROVER_README.md`. In short: `lake exe cache get`, then `lake build`.
- `dicut_fourth_18070` uses the sources of `dicut_18070`: run `assemble.sh` in its project folder first.
- `lean/gate.log` in each folder is the record of the gate run. `lean/Challenge.lean` is the statement file; read it first, because a Lean proof proves exactly what that file says.

## Limits

- All reviews are AI reviews. A referee pass is not a peer review.
- "Lean-verified" means: a Lean 4 proof of the statements in `lean/Challenge.lean` passed the gate. That these statements say the same as the source paper was checked by AI referees and by the author, not by a specialist.
- The written proofs outside Lean (the two `more_results` folders) have AI reviews only.
- The search for earlier or parallel work was bounded. On 22 December 2026 it found no public statement of the Gauss-sum results or of the P(n) results; it found the parallel work on B(n) listed in `PARALLEL_WORK.md`. A negative search is not a proof that no such work exists.
- The questions were days old when they were answered. "Open" means: stated as open by the authors of the source paper.

## Notes on the files

- This repository is an extract of a larger private working repository. Item numbers and the files `ALL_RESULTS.md` and `IMPORTANCE.md` in the `INDEX.md` files refer to that working list. References to items 186 and 190 (`cuts_18070`, `cuts_add_18070`) point to notes that are not included here.
- The source papers are not included; follow the arXiv links.

## Versions

- 1.0 (22 December 2026): the Lean proofs and the written proofs.
- 1.1 (22 December 2026): the two papers in `papers/`; corrected numbers of three cited lemmas of arXiv 2612.18070 (see `lean_verified/dicut_18070/CORRECTIONS.md`).

## Licence

- Lean code and programs: Apache License 2.0 (`LICENSE`).
- Text (notes, proofs, reports): CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.

## How to cite

Shreedhar Pandey, "Lean-verified answers to open questions: Gauss sums and tournament cuts", Zenodo, 2026, https://doi.org/10.5281/zenodo.25519300 (this DOI resolves to the latest version; version 1.0 is https://doi.org/10.5281/zenodo.25519301). Repository: https://github.com/Shree-git/lean-verified-open-questions. See `CITATION.cff`.
