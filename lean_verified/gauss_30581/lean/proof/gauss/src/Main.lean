import Lemmas.CoreA
import Lemmas.Reduce1
import Lemmas.BCore
import Lemmas.Reduce2

namespace GaussVanishing

theorem conjecture_9_1 (a q : ℕ) (ha : 0 < a) (hq : 0 < q) (haq : Nat.Coprime a q)
    (u : ℤ) (v : ℕ) (hv : 2 ≤ v) (huv : Int.gcd u v = 1)
    (w : ℕ) (hwq : w ∣ q) (hwv : Nat.Coprime w v)
    (hrest : ∀ p : ℕ, p.Prime → p ∣ q / w → p ∣ v)
    (hwodd : Odd w) (hnot : ¬ (v = 2 ∧ Odd q))
    (k0 : ℤ) (L : ℕ) :
    S a q u v k0 L = 0 ↔ v * q ∣ L := by
  exact reduce1 coreA a q ha hq haq u v hv huv w hwq hwv hrest hwodd hnot k0 L

theorem assertion_A (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ) (hu : Int.gcd u W = 1)
    (θ : ℂ) (P : ℕ) (hθ : orderOf θ = P) (hP : 3 ≤ P) (hPW : Nat.Coprime P W)
    (k0 : ℤ) (L : ℕ) :
    twistedSum θ u b W k0 L = 0 ↔ P * period s W b ∣ L := by
  exact coreA s n W hn hW u b hu θ P hθ hP hPW k0 L

theorem conjecture_9_2 (w : ℕ) (hw : Odd w) (a : ℤ) (ha : Int.gcd a w = 1) (k0 : ℤ) (L : ℕ) :
    T2sum a w k0 L = 0 ↔
      (Even L ∧ ((w : ℤ) ∣ (L : ℤ) ∨ (w : ℤ) ∣ dcentre k0 L)) := by
  exact reduce2 coreB w hw a ha k0 L

theorem assertion_B (s n W : ℕ) (hn : Odd n) (hW : W = 2 ^ s * n)
    (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨
           (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hd : Odd d) (hdW : (W : ℤ) ∣ u * d + b - ((W / 2 : ℕ) : ℤ))
    (k0 : ℤ) (L : ℕ) :
    twistedSum 1 u b W k0 L = 0 ↔
      ((W : ℤ) ∣ (L : ℤ) ∨ (W : ℤ) ∣ dcentre k0 L - d) := by
  exact coreB s n W hn hW u b hyp d hd hdW k0 L

end GaussVanishing
