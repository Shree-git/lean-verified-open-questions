import Mathlib

/-!
# Vanishing of incomplete quadratic Gauss sums with a rational linear term

Statement file (all proofs `sorry`).

Source: A. Pulido Iniesta, "On the vanishing of incomplete quadratic Gauss sums
with a rational linear term", arXiv 2612.30581v1, Conjectures 9.1 and 9.2 of
Section 9 (TeX labels `conj:13.2`, `conj:13.3`), together with two general
assertions A and B from which they follow.

Conventions.
* `e x = exp(2 π i x)` for real `x`.
* An interval of integers is given by its smallest element `k0 : ℤ` and its
  number of elements `L : ℕ`; its integer points are `Finset.Ico k0 (k0 + L)`.
* The double centre is `D = 2 k0 + L - 1`. The source defines it only for
  `L ≥ 1`; here the same formula is used for every `L`. For `L = 0` every sum is
  empty, hence `0`, and every right-hand side below is also true (because
  `x ∣ 0`), so the statements hold trivially there.
-/

open Complex Finset

noncomputable section

namespace GaussVanishing

/-- `e x = exp(2 π i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The integers `k0, k0 + 1, …, k0 + L - 1`. -/
def interval (k0 : ℤ) (L : ℕ) : Finset ℤ := Finset.Ico k0 (k0 + L)

/-- The double centre `D = 2 k0 + L - 1` (sum of the smallest and largest element
when `L ≥ 1`). -/
def dcentre (k0 : ℤ) (L : ℕ) : ℤ := 2 * k0 + L - 1

/-! ## Conjecture 9.1 (TeX label `conj:13.2`) -/

/-- The sum `S = ∑_{k ∈ I} e((a k² + (u/v) k)/q)` (eq:S / eq:Sgeneral with the
sign absorbed into `u : ℤ`). -/
def S (a q : ℕ) (u : ℤ) (v : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L, e (((a : ℝ) * (k : ℝ) ^ 2 + ((u : ℝ) / (v : ℝ)) * (k : ℝ)) / (q : ℝ))

/-- Conjecture 9.1. `w` is the part of `q` coprime with `v`: a divisor of `q`
coprime with `v` such that every prime of `q / w` divides `v`. -/
theorem conjecture_9_1 (a q : ℕ) (ha : 0 < a) (hq : 0 < q) (haq : Nat.Coprime a q)
    (u : ℤ) (v : ℕ) (hv : 2 ≤ v) (huv : Int.gcd u v = 1)
    (w : ℕ) (hwq : w ∣ q) (hwv : Nat.Coprime w v)
    (hrest : ∀ p : ℕ, p.Prime → p ∣ q / w → p ∣ v)
    (hwodd : Odd w) (hnot : ¬ (v = 2 ∧ Odd q))
    (k0 : ℤ) (L : ℕ) :
    S a q u v k0 L = 0 ↔ v * q ∣ L := by
  sorry

/-! ## Conjecture 9.2 (TeX label `conj:13.3`): Theorem 5.7 of the source (label `thm:9.11`) without "squarefree" -/

/-- The twisted sum `T = ∑_{k ∈ I} e(a k² / w) (-1)^k`. -/
def T2sum (a : ℤ) (w : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L, e ((a : ℝ) * (k : ℝ) ^ 2 / (w : ℝ)) * (-1 : ℂ) ^ k

/-- Conjecture 9.2. -/
theorem conjecture_9_2 (w : ℕ) (hw : Odd w) (a : ℤ) (ha : Int.gcd a w = 1) (k0 : ℤ) (L : ℕ) :
    T2sum a w k0 L = 0 ↔
      (Even L ∧ ((w : ℤ) ∣ (L : ℤ) ∨ (w : ℤ) ∣ dcentre k0 L)) := by
  sorry

/-! ## Assertions A and B

`W = 2^s n` with `n` odd and `Q(k) = u k² + b k` with integer coefficients.
(The written proof calls the exponent of `2` `a`; it is called `s` here.) -/

/-- The sum `∑_{k ∈ I} θ^k e(Q(k)/W)`. -/
def twistedSum (θ : ℂ) (u b : ℤ) (W : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L,
    θ ^ k * e (((u : ℝ) * (k : ℝ) ^ 2 + (b : ℝ) * (k : ℝ)) / (W : ℝ))

/-- The period `T(W)`: `W / 2` if (`s = 1` and `b` odd) or (`s ≥ 2` and `b` even),
and `W` otherwise. -/
def period (s W : ℕ) (b : ℤ) : ℕ :=
  if (s = 1 ∧ Odd b) ∨ (2 ≤ s ∧ Even b) then W / 2 else W

/-- Assertion A. `θ` has multiplicative order `P ≥ 3` with `gcd(P, W) = 1`. -/
theorem assertion_A (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ) (hu : Int.gcd u W = 1)
    (θ : ℂ) (P : ℕ) (hθ : orderOf θ = P) (hP : 3 ≤ P) (hPW : Nat.Coprime P W)
    (k0 : ℤ) (L : ℕ) :
    twistedSum θ u b W k0 L = 0 ↔ P * period s W b ∣ L := by
  sorry

/-- Assertion B. `d` is any odd integer with `u d + b ≡ W / 2 (mod W)`; under the
hypotheses its residue modulo `W` is unique (for `s = 1` it is the odd lift of
the solution modulo `n`), so the statement does not depend on the choice. -/
theorem assertion_B (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨
           (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hd : Odd d) (hdW : (W : ℤ) ∣ u * d + b - ((W / 2 : ℕ) : ℤ))
    (k0 : ℤ) (L : ℕ) :
    twistedSum 1 u b W k0 L = 0 ↔
      ((W : ℤ) ∣ (L : ℤ) ∨ (W : ℤ) ∣ dcentre k0 L - d) := by
  sorry

end GaussVanishing
open GaussVanishing
set_option pp.notation false
set_option pp.coercions true
#print GaussVanishing.e
#print GaussVanishing.interval
#print GaussVanishing.dcentre
#print GaussVanishing.S
#print GaussVanishing.T2sum
#print GaussVanishing.period
#print GaussVanishing.twistedSum
#check GaussVanishing.conjecture_9_1
#check GaussVanishing.conjecture_9_2
#check GaussVanishing.assertion_A
#check GaussVanishing.assertion_B
#print orderOf
#check pow_orderOf_eq_one
#check orderOf_eq_zero_iff
#check orderOf_dvd_iff_pow_eq_one
