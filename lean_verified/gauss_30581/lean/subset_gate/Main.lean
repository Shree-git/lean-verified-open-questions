import Lemmas.CoreA
import Lemmas.Reduce1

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

end GaussVanishing
