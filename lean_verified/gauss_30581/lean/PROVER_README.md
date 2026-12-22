# Assertions A and B and Conjectures 9.1 and 9.2

The four exports in `Main` are in the namespace `GaussVanishing`. The interval is
[A, A + L), its double centre is D = 2A + L − 1, and W is the full modulus.
In A, P is the order of the twist. In B, d is the prescribed odd reflection centre
in double-centre coordinates, and the centre offset is D − d.

## Module map in dependency order

The map lists the 69 local modules imported directly or indirectly by `Main`, followed
by `Main` itself. The first 69 names omit the prefix `Lemmas.`. The 17 entries
marked “second author” identify that contributor’s modules.

- `Defs` — twistedSum, period: definitions shared with the statements.
- `Goals` — GoalA, GoalB, Goal1, Goal2: propositions used as interfaces, not extra hypotheses of Main.
- `Bridge` — twisted_eq: express each phase as a power of a fixed primitive root.
- `IntegerPoly` — integer_sum: represent simultaneous powers by one integer polynomial.
- `PowerTransfer` — power_zero: transfer vanishing to coprime powers by minimal polynomials.
- `Orthogonal` — invert_freq: recover weighted exponent fibres by finite Fourier inversion.
- `Lifts` — lift_eq: coefficients on lifts of the same lower prime-power residue agree.
- `SplitCRT` — split_zero: separate coprime modulus factors while fixing the twist.
- `SimplePrime` — delete_simple: a missing quadratic value forces every prime fibre to vanish.
- `Intervals` — interval_range, interval_add: reindex and split integer intervals (second author).
- `Progressions` — progression: isolate a residue class with exact endpoint bounds (second author).
- `Restrict` — restrict_child: isolate multiples of p and remove p squared from the modulus.
- `SmallSum` — small_sum: for odd prime p, p times an integral root sum cannot be a nonzero sum of at most two roots.
- `ShortTail` — tail_partner, tail_empty: cancelling terms in a gap reflect about its midpoint.
- `LiftSum` — split_lifts: a lower fibre equals p times a single lift.
- `Blocks` — block_zero: sum complete blocks with a nontrivial geometric multiplier (second author).
- `Endpoint` — align_length: use the short tail to prove that length equals p times child length.
- `PeriodA` — period_quad, suffA: the stated period preserves Q modulo W and gives sufficiency.
- `RepeatA` — repeatA: align the repeated-prime interval and obtain vanishing of all lifted fibres.
- `TranslateA` — child_length: shift the linear coefficient and use induction on the restricted sum.
- `DescendA` — descendA: combine simple and repeated primes to obtain divisibility and fibre data.
- `ReduceChar` — char_drop: remove the two-power phase while preserving the odd twist order.
- `EdgesA` — slice_formula: express a residue sum by its first terms at both interval boundaries.
- `NormalizeA` — normalize_pair: remove full blocks and complement to at most half a block.
- `GoodEdge` — large_edges: four disjoint candidate triples cannot all encounter exceptional edges.
- `NineA` — nine_impossible: force order four and eliminate both possible endpoint residues.
- `PrimeEdges` — paired_dvd: combine the prime gap, modulus nine and large prime-power cases.
- `FibreA` — fibre_dvd: split unit fibres into opposite residues and recover the missing prime factor.
- `OddStepA` — odd_step: use two distinct primes via a gcd, or finish with the single-prime result.
- `EvenA` — even_A: apply induction to both parities and prove their counts coincide.
- `GeoA` — small_A, geo_cancel: geometric bases and a conjugation identity for paired sums.
- `HalfA` — half_split, half_geo: project modulo W/2 and evaluate the two progressions.
- `ReflectA` — reflect_A: compare reflected pairs to exclude nonperiodic lengths for odd b.
- `CoreA` — hit_all, coreA: strong induction on W for necessity, then apply suffA.
- `UnitKernel` — unit_kernel: reindex a sum over units by a unit multiplier (second author).
- `Relabel` — relabel: compare sums of squared magnitudes over unit frequencies (second author).
- `RationalCRT` — main_reduction: reduce the rational sum to a twist of order v(q/w) (second author).
- `Reduce1` — reduce1: check the order and coprimality hypotheses and apply GoalA (second author).
- `Reduce2` — reduce2 (hB : GoalB) : Goal2: conjecture 9.2 from assertion B: the alternating sum modulo w (w odd) equals the B-sum modulo 2w with u = 2a, b = w and centre d = w (red2_T2sum_eq_twistedSum); the B alternatives translate to "L even and (w | L or w | D)" (red2_two_mul_dvd_iff) (second author).
- `BPower` — powerB: assertion B when W = 2^s (base case n = 1) (second author).
- `BSuff` — b_suff: sufficiency: W | L (half-period sign flip on blocks) or W | D − d (reflection k ↦ d − k negates terms) gives a zero sum (second author).
- `BExchange` — exchangeB: swaps length and centre offset modulo W while keeping the sum zero (start replaced by d − A + 1 modulo W; the changed segment is reflection-symmetric); b_reflect_zero is the reflection lemma (second author).
- `BEnd0` — b_len_fibre, b_cen_fibre, b_short, b_fibres_phase, b_combine: every h-fibre vanishes on the aligned interval (block length case or reflection centre case); a short end of fewer than p terms then forces every p·h-fibre of the actual interval to vanish (norm bound for an algebraic integer); zero fibres kill any w-periodic phase of the exponent; two coprime phases recombine into one modulus (second author).
- `BDefs` — BHyp, BNec: the B hypotheses at a modulus and the necessity statement used as induction hypothesis, with transfer to W/p and to a new odd linear coefficient (second author).
- `BDeep` — b_fib_deep: exponent e ≥ 2, in coordinates with p^e | b and p^e | d: the child at W/p² (by induction) gives the length or centre case, the aligned interval is built, and all p^e-fibres vanish (second author).
- `BDrop` — b_fibres, b_drop: for p^e ∥ W (e ≥ 1), all p^e-fibres vanish in the original coordinates (e = 1 by simple units, e ≥ 2 by translation and b_fib_deep), and the descent conclusion is W/p | L or W/p | D − d (second author).
- `BAlt` — b_alt, b_lcm: the alternative at each odd prime; two distinct primes with the same alternative give W | L or W | D − d (second author).
- `BCount` — b_count: equal sums at the power of two give equal signed counts after reflection.
- `BTwoFibre` — odd_centres: split an odd prime-power fibre into reflected residues, counting fixed points with their multiplicity.
- `RatioCalc` — ratio_decrease, root_sine: prove strict decrease on the first sine lobe and express chord lengths by sines.
- `RatioMax` — ratio_max, ratio_le: fold the angle to prove strict and weak bounds for chord ratios at unit frequencies.
- `BFourier` — ft_affine, ft_inv_zero, count_ft: transform affine changes, shift invariance and interval counts on a finite cycle.
- `BCompare` — compare_impossible: compare two frequencies of a shift-invariant sum of differences and contradict the strict ratio bound.
- `BSlope` — slope_contra: apply the comparison to the slope congruent to −1 modulo p and 1 modulo 2r.
- `BIndex` — b_index: choose progression indices so the first reflected shift avoids 0 and ±1 modulo 2pr.
- `BGrid` — count_progression, pair_progression: restrict counts to a progression and write a reflected pair as iterated differences.
- `BFace` — face_shift: the sum of four reflected centre counts is unchanged by the allowed shift.
- `BPath` — b_path: realize the four reflection congruences by affine functions on progressions.
- `BRoute` — b_route: combine the choice of indices, affine paths and shift invariance to obtain the slope contradiction.
- `BLaw` — law, conclude: derive the required shift invariance from the fibre data and apply the two-prime argument.
- `BTwo` — twoB: discharge the two-prime case when the two primes give opposite alternatives.
- `BBoxFourier` — box_ft, box_char: project the supported signed difference onto a family of p frequencies.
- `BMass` — box_mass, mass_odd: extract coefficients modulo p; nonzero coefficients at distinct residues have equal Nth powers.
- `BAdjacent` — mass_res, mass_adj: force p to divide the even shift and identify the odd shift up to sign.
- `BBox` — box_complex, signed_box: prove the shift alternatives for arbitrary interval counts, then specialize to signed indicators.
- `BOneRuns` — run_even, run_finish: use consecutive indices to force an even quotient and then full divisibility of the centre offset.
- `BOneReflect` — one_pair, one_rule: identify a reflected pair with the signed difference and verify the support condition for the box lemma.
- `BOne` — oneB: apply the one-prime argument when W/p divides the length.
- `BCore` — coreB : GoalB: sufficiency by b_suff; necessity by strong induction on W: n = 1 by powerB; one odd prime by oneB (after exchangeB if the centre alternative holds); two primes by lcm or twoB (either orientation); three or more primes by pigeonhole and lcm (second author).
- `Main` — assertion_A, assertion_B, conjecture_9_1, conjecture_9_2: apply coreA, coreB, reduce1 coreA and reduce2 coreB respectively.

## Differences from the written proof

### Assertion A and Conjecture 9.1

No explicit Galois automorphisms are constructed. Transfer uses divisibility by a rational
cyclotomic minimal polynomial. Splitting w and m uses the power w+m modulo wm, with the
twist fixed by CRT. Relabelling uses the nonnegative unit-frequency energy in both directions.
The short-sum bound adjoins one primitive root. Instead of computing a field norm it invokes
NumberField.Embeddings.pow_eq_one_of_norm_le_one and contradicts the strict embedding bound.
For repeated odd primes, all lower fibres of the aligned interval vanish, including nonunits.
The tail lies in a single gap between multiples of p. A nonempty tail forces cancellation of
the central adjacent pair, impossible for the twist. Thus there is no second descent at W/p.
Reduction to characteristic two evaluates an integer polynomial using cyclotomic divisibility
in an algebraic closure of the field of two elements, without choosing a prime ideal.
For w > 12, four triples near the start replace the global cyclic edge count; only three
boundary exceptions remain there. For w = 9 (not necessarily W = 9), residues 4 and 5
force an endpoint at 5, then P = 4 and normalized length 12. The two explicit identities
would force 10 times a nonzero twist power to vanish; P = 4 excludes characteristic two.
At powers of two, even b uses the child lemma twice after a translation by one. For odd b,
averaging odd frequencies projects directly to classes modulo W/2. Conjugation of the paired
geometric identity replaces the magnitude comparison; raising opposite phases to W removes
the sign, and the first two reflected pairs force P to divide 2. Moduli 1 and 2 are geometric.

### Assertion B: prime descent

The descent changes at an odd prime p with exponent e ≥ 2. Write h = p^(e−1).
The written proof shows that the coefficients H(x) vanish only for units x, then treats the multiples of p separately, using the actual child progression and geometric summation or reflection at modulus W/p. The formal proof shows instead that every h-fibre of the aligned interval I₀ vanishes, for all classes and not just units. In the length case the half-period shift lies inside each fibre class and flips the sign of the weight. In the centre case reflection in the new centre maps each fibre class to itself and negates the weight.

The short-end argument with the algebraic-integer norm bound then applies to every class, because in a run of fewer than p consecutive integers at most two terms meet a class. So every p^e-fibre of the actual interval vanishes, which gives zero directly for any p^(e−1)-periodic phase of the exponent with the same fibre weights. The multiples-of-p step is not needed. The child induction at W/p² is still used, to choose I₀ through the length or centre alternative. The e = 1 case (deletion of a simple prime), the recombination of phases and the final induction at W/p follow the written proof.

B is stated with explicit parameters. The case split on the number of distinct odd prime factors uses successive least prime factors, with pigeonhole when there are three or more primes.

### Assertion B: two distinct odd primes

The proof uses the two frequencies 1 and ε, where ε is −1 modulo p and 1 modulo 2r.
Since ε² ≡ 1 modulo 2pr, the affine change swaps those frequencies. The first chord
ratio is strictly smaller at ε than at 1;
the second ratio cannot increase. The two equalities of magnitudes would require
the opposite ordering. There is no need to compare the full sets of maximizing frequencies.

### Assertion B: one odd prime

For N = p^e, the proof uses counts modulo 2N rather than reducing the length to
less than 2N. The general lemma `box_complex` applies directly to these counts;
`signed_box` recovers the indicator version. Finite Fourier projection replaces
the orbit count in the written proof. For e = 1 the signed difference vanishes
identically, and frequency 1 forces the even shift a to be 0 modulo 2N.

For e ≥ 2 evaluate at frequencies 1 + 2(N/p)i for i modulo p. Support in one
residue class makes the transforms differ by a character. After removing common
factors and applying character orthogonality, the four contributions at residues
0, a, b, a + b must combine into two adjacent masses. With R a primitive 2Nth
root, their weights are T and −RT. Since (−R)^N = 1, distinct nonzero masses
have equal Nth powers. Comparing the four contributions, including collisions,
forces p | a. Unless 2N | a, the weights then give b ≡ ±1 modulo 2N.

For even M = 2^(s−1), testing the first and last pairs of indices suffices to
rule out a change of quotient: otherwise two consecutive quotient values would
both be even. Once the quotient is constant, the exceptional sign alternative
would give N ≥ 9 and N dividing either 2i + 1 or 2i + 1 − 2M at each i.
Indices 0 and 1 would force N | 2. For M = 1, index 0 alone gives a contradiction.

## Conjecture 9.2 from assertion B

Take s = 1, n = w, W = 2w, u = 2a and b = d = w. The hypotheses hold because
w is odd and a is coprime to w; u·d + b − W/2 = 2aw. The linear term contributes
the alternating sign, and the quadratic phase has coefficient a/w.

Assertion B gives 2w | L or 2w | D − w. The first condition means L is even and
w | L. Since w is odd and D has parity opposite to L, the second means L is even
and w | D. Thus evenness is required in both branches.

## Build and checks

From the project root, run `lake build Main:leanArts`. All four exported signatures
matched the locked statements, and each export reported only `propext`,
`Classical.choice` and `Quot.sound`. Clean-build time: not checked.
Independent full-gate result: not checked by the authors of this note.
