import Lemmas.Goals
import Lemmas.RationalCRT

/-! Conjecture 9.1 from assertion A through the rational reduction. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem reduce1 (hA : GoalA) : Goal1 := by
  intro a q _ha hq haq u v hv huv w hwq hwv hrest hwodd hnot k0 L
  obtain ⟨U, B, hU, hiff⟩ := main_reduction a q hq haq u v w hv huv hwq hwv hrest k0 L
  rw [hiff]
  set m := q / w with hm
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hwq hq
  have hqwm : q = w * m := (Nat.mul_div_cancel' hwq).symm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hqwm; omega
    · exact h0
  have hwm : Nat.Coprime w m := by
    refine Nat.coprime_of_dvd fun p hpp h1 h2 => ?_
    have h3 : p ∣ Nat.gcd w v := Nat.dvd_gcd h1 (hrest p hpp h2)
    rw [Nat.Coprime.gcd_eq_one hwv] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
  have hMw : Nat.Coprime (v * m) w := (Nat.Coprime.mul_right hwv hwm).symm
  have hMpos : 0 < v * m := Nat.mul_pos (by omega) hmpos
  have hord : orderOf (root (v * m)) = v * m :=
    ((root_primitive (v * m) hMpos).eq_orderOf).symm
  have hM3 : 3 ≤ v * m := by
    by_contra hlt
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h | h
      · omega
      · have : v * 2 ≤ v * m := Nat.mul_le_mul_left v h
        omega
    have hv2 : v = 2 := by rw [hm1] at hlt; omega
    apply hnot
    refine ⟨hv2, ?_⟩
    rw [hqwm, hm1, mul_one]
    exact hwodd
  have key := hA 0 w w hwodd (by simp) U B hU (root (v * m)) (v * m) hord hM3 hMw k0 L
  rw [key]
  have hper : period 0 w B = w := by
    unfold period
    simp
  rw [hper, hqwm]
  constructor
  · intro h
    have : v * (w * m) = v * m * w := by ring
    rw [this]; exact h
  · intro h
    have : v * m * w = v * (w * m) := by ring
    rw [this]; exact h

end GaussVanishing
