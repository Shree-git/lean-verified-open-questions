# Lean 4 formalisation: the exact bisection number of tournaments of odd order (arXiv 2612.18070)

Status: COMPLETE. All seven theorems of the locked `Challenge.lean`
(sha256 12c1e43b4a938f4ae202e723b76183ce2eacb80c39cb03ef00541263c8ad56fe) are proved in
`proof/cuts_all/src/Main.lean`, which imports the modules in `src/Lemmas/` (17 files, about 3,200 lines).
No `sorry`, no `native_decide`, no new axiom; axioms = propext, Classical.choice, Quot.sound.

Theorems (namespace `TournamentBisection`), for n = 2k + 1, k >= 1:

- `T_upper`: there is a tournament T with 2 B(T) + 1 <= k^2 + C(n).
- `T_lower_large`: if 4 (C(n) - 3) < k, every tournament has k^2 + C(n) <= 2 B(T) + 1.
- `T_residual`: the same lower bound for k = 11, 14, 15, 16, 19, 20, 35.
- `T_small`: the same lower bound for 1 <= k <= 10.
- `T_lower`: the lower bound for every k >= 1.
- `T_exact`: 2 B(n) + 1 = k^2 + C(n).
- `T_exact_literal`: B(n) = (k^2 + C(n) - 1) / 2 with natural-number subtraction and division.

## Authors and versions

- Two AI agents of one model family wrote the proof in parallel against a shared interface
  (`Core3`, `core3_interface` in `Lemmas/Core.lean`). Agent 1: `Defs`, `Reduction`, `Landau`, `Upper`,
  `Swap`, `Layers`, `Core`, `MinSub`, `Summary`, `Check`, `Small`, `Assembly`, `Exact`. Agent 2: `Arith`,
  `OrderStat`, `LowerLarge`, `CGap`.
- Written on Lean 4.33.1 with Mathlib commit 0df444a360. The gated project here uses Lean 4.35.0 and
  Mathlib commit 56a005855e (see `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`); the same sources
  build on both.
- `src/Statements.lean` is an empty module that the gate template needs.

## How the proof goes

- `Reduction`: B(T) = k(k+1)/2 - mu(T), with mu(T) the least |sum over a k-set of (outdegree - k)|.
- `Landau`, `Upper`: a score list with the wanted value of mu is realised by a tournament (Landau's theorem
  is proved here).
- `Swap`, `Layers`, `Core`: the sign lemma for a counterexample score list (statement (3) of the note),
  without sorting, with a dummy vertex for sets of size k + 1.
- `Arith`, `OrderStat`, `LowerLarge`, `CGap`: arithmetic of C(n), the order-statistic argument for
  4 (C - 3) < k, and the fact that this holds for every k >= 11 outside the seven residual values
  (`decide` in the kernel for 11 <= k < 84; a square-root argument for k >= 84).
- `MinSub`, `Summary`, `Check`, `Small`: a checker on group summaries with a soundness proof; the finite
  cases k <= 10 and the seven residual values are closed by `decide +kernel` (kernel evaluation; no
  compiler trust). k = 35 is split into 19 declarations.
- `Assembly`, `Exact`: the case split, the infimum over all tournaments and the literal form.

Deviations from the written note: the small orders k <= 10 use the same summary checker as the residual
orders (the note uses an enumeration of all score sequences); no sorting of the score list.

## Reproduce

    cd proof/cuts_all
    lake exe cache get          # Mathlib for the pinned commit
    lake build Lemmas Main      # about two minutes after Mathlib; peak memory below 8 GiB
    lake env lean AxiomsCheck.lean

`gate.log` is the output of the strict gate (lock of `Challenge.lean`, token scan, build, axioms, comparison
of the seven statement types with the locked file, comparator with three kernels). `axioms_prover.txt` is the
prover's own axiom listing. `REFEREE_statement_fidelity.md` is the statement-fidelity report on `Challenge.lean`
(written before the proof existed; that referee did not compile the file; the gate compiles it).
