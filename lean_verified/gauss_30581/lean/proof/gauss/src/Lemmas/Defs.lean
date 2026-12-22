import Mathlib

/-! Definitions copied without change from Challenge.lean. -/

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

/-- The sum `S = ∑_{k ∈ I} e((a k² + (u/v) k)/q)` (eq:S / eq:Sgeneral with the
sign absorbed into `u : ℤ`). -/
def S (a q : ℕ) (u : ℤ) (v : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L, e (((a : ℝ) * (k : ℝ) ^ 2 + ((u : ℝ) / (v : ℝ)) * (k : ℝ)) / (q : ℝ))

/-- The twisted sum `T = ∑_{k ∈ I} e(a k² / w) (-1)^k`. -/
def T2sum (a : ℤ) (w : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L, e ((a : ℝ) * (k : ℝ) ^ 2 / (w : ℝ)) * (-1 : ℂ) ^ k

/-- The sum `∑_{k ∈ I} θ^k e(Q(k)/W)`. -/
def twistedSum (θ : ℂ) (u b : ℤ) (W : ℕ) (k0 : ℤ) (L : ℕ) : ℂ :=
  ∑ k ∈ interval k0 L,
    θ ^ k * e (((u : ℝ) * (k : ℝ) ^ 2 + (b : ℝ) * (k : ℝ)) / (W : ℝ))

/-- The period `T(W)`: `W / 2` if (`s = 1` and `b` odd) or (`s ≥ 2` and `b` even),
and `W` otherwise. -/
def period (s W : ℕ) (b : ℤ) : ℕ :=
  if (s = 1 ∧ Odd b) ∨ (2 ≤ s ∧ Even b) then W / 2 else W

end GaussVanishing
