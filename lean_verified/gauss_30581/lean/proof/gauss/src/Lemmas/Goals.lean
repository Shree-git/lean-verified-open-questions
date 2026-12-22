import Lemmas.Defs

namespace GaussVanishing

def GoalA : Prop := ∀ (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ) (hu : Int.gcd u W = 1)
    (θ : ℂ) (P : ℕ) (hθ : orderOf θ = P) (hP : 3 ≤ P) (hPW : Nat.Coprime P W)
    (k0 : ℤ) (L : ℕ),
    twistedSum θ u b W k0 L = 0 ↔ P * period s W b ∣ L

def GoalB : Prop := ∀ (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨
           (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hd : Odd d) (hdW : (W : ℤ) ∣ u * d + b - ((W / 2 : ℕ) : ℤ))
    (k0 : ℤ) (L : ℕ),
    twistedSum 1 u b W k0 L = 0 ↔
      ((W : ℤ) ∣ (L : ℤ) ∨ (W : ℤ) ∣ dcentre k0 L - d)

def Goal1 : Prop := ∀ (a q : ℕ) (ha : 0 < a) (hq : 0 < q) (haq : Nat.Coprime a q)
    (u : ℤ) (v : ℕ) (hv : 2 ≤ v) (huv : Int.gcd u v = 1)
    (w : ℕ) (hwq : w ∣ q) (hwv : Nat.Coprime w v)
    (hrest : ∀ p : ℕ, p.Prime → p ∣ q / w → p ∣ v)
    (hwodd : Odd w) (hnot : ¬ (v = 2 ∧ Odd q))
    (k0 : ℤ) (L : ℕ),
    S a q u v k0 L = 0 ↔ v * q ∣ L

def Goal2 : Prop := ∀ (w : ℕ) (hw : Odd w) (a : ℤ) (ha : Int.gcd a w = 1) (k0 : ℤ) (L : ℕ),
    T2sum a w k0 L = 0 ↔
      (Even L ∧ ((w : ℤ) ∣ (L : ℤ) ∨ (w : ℤ) ∣ dcentre k0 L))

end GaussVanishing
