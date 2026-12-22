import Lemmas.RepeatA

namespace GaussVanishing
open Finset

theorem gcd_nat_right (u : ℤ) (W : ℕ) :
    Int.gcd u W = 1 ↔ Nat.Coprime u.natAbs W := by
  rw [Int.gcd_def, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one]

theorem gcd_restrict {u : ℤ} {W m : ℕ} (hu : Int.gcd u W = 1) (hm : m ∣ W) :
    Int.gcd u m = 1 :=
  (gcd_nat_right u m).mpr (((gcd_nat_right u W).mp hu).of_dvd_right hm)

theorem unit_not_dvd {u : ℤ} {W p : ℕ} (hu : Int.gcd u W = 1) (hp : p.Prime)
    (hd : p ∣ W) : ¬ (p : ℤ) ∣ u := by
  rw [Int.natCast_dvd, ← hp.coprime_iff_not_dvd]
  exact ((gcd_nat_right u p).mp (gcd_restrict hu hd)).symm

theorem choose_shift (w : ℕ) (u b : ℤ) (ho : Odd w) (hu : Int.gcd u w = 1) :
    ∃ t : ℤ, (w : ℤ) ∣ b + 2*u*t := by
  have h2 : Nat.Coprime 2 w := Nat.coprime_two_left.mpr ho
  have hg : Int.gcd (2*u) w = 1 := by
    rw [gcd_nat_right, Int.natAbs_mul]
    exact h2.mul_left ((gcd_nat_right u w).mp hu)
  have h := Int.gcd_eq_gcd_ab (2*u) w
  rw [hg, Nat.cast_one] at h
  refine ⟨-(2*u).gcdA w * b, (2*u).gcdB w * b, ?_⟩
  linear_combination b*h

theorem shift_zero (θ : ℂ) (u b : ℤ) (W : ℕ) (a t : ℤ) (L : ℕ)
    (hw : 0 < W) (ht : θ ≠ 0) (hz : twistedSum θ u b W a L = 0) :
    twistedSum θ u (b+2*u*t) W (a-t) L = 0 := by
  rw [twisted_eq] at hz ⊢
  have he := interval_shift (fun k => θ^k * root W ^ quad u b k) (a-t) t L
  rw [sub_add_cancel, hz] at he
  have hr := ((root_primitive W hw).isUnit hw.ne').ne_zero
  apply mul_left_cancel₀ (phase_nonzero θ W u b hw ht t)
  rw [mul_zero, he, mul_sum]
  apply sum_congr rfl
  intro k _
  have hq : quad u b (k+t) = quad u b t + quad u (b+2*u*t) k := by unfold quad; ring
  unfold phase
  rw [hq, zpow_add₀ hr, zpow_add₀ ht]
  ring

def AHit (W : ℕ) : Prop :=
  ∀ (s n : ℕ), Odd n → W = 2^s*n → ∀ (u b : ℤ), Int.gcd u W = 1 →
    ∀ (θ : ℂ) (P : ℕ), IsPrimitiveRoot θ P → 3 ≤ P → Nat.Coprime P W →
    ∀ (a : ℤ) (L : ℕ), twistedSum θ u b W a L = 0 → P * period s W b ∣ L

theorem child_length (s n m p j P : ℕ) (u b : ℤ) (θ : ℂ) (a : ℤ) (L : ℕ)
    (hn : Odd n) (hm : m = 2^s*n) (hm' : 0 < m)
    (hp : p.Prime) (ho : Odd p) (hb : (p : ℤ) ∣ b)
    (hu : Int.gcd u ((p^(j+2)*m : ℕ) : ℤ) = 1)
    (hP : 3 ≤ P) (ht : IsPrimitiveRoot θ P) (hc : Nat.Coprime P (p^(j+2)*m))
    (hz : twistedSum θ u b (p^(j+2)*m) a L = 0) (hi : AHit (p^j*m)) :
    ∃ A : ℤ, ∃ l : ℕ, a ≤ p*A ∧ p*A < a+p ∧
      a+L ≤ p*(A+l) ∧ p*(A+l) < a+L+p ∧ P*(p^(j+1)*period s m b) ∣ p*l := by
  have hw : p^(j+2)*m = p*(p*(p^j*m)) := by ring
  rw [hw] at hc hz hu
  have hd : p^j*m ∣ p*(p*(p^j*m)) :=
    (dvd_mul_left _ p).trans (dvd_mul_left _ p)
  have hpc := (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨A,l,ha,ha',hb,hb',hz'⟩ := restrict_child θ u B p (p^j*m) P a L hp
    (unit_not_dvd hu hp (dvd_mul_right _ _)) (Nat.mul_pos (pow_pos hp.pos _) hm')
    (by omega) hc.symm ht.pow_eq_one hz
  have hl := hi s (p^j*n) (ho.pow.mul hn) (by rw [hm]; ring) u B (gcd_restrict hu hd)
    (θ^p) P (ht.pow_of_coprime p hpc.symm) hP (hc.of_dvd_right hd) A l hz'
  rw [period_mul s m n _ B hm] at hl
  have hev : Even ((p : ℤ)*B-B) := by
    obtain ⟨r,hr⟩ := ho
    refine ⟨r*B, ?_⟩
    rw [hr]; push_cast; ring
  refine ⟨A,l,ha,ha',hb,hb',?_⟩
  rw [period_parity s m _ B hev, show P*(p^(j+1)*period s m B) =
    p*(P*(p^j*period s m B)) by ring]
  exact Nat.mul_dvd_mul_left p hl

end GaussVanishing
