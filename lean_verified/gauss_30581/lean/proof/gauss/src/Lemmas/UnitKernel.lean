import Lemmas.Bridge

/-! A sum of `root P` over the unit group is unchanged when the exponent is
multiplied by an integer prime to `P`. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem unit_kernel (P : ℕ) [NeZero P] (a b : ℤ) (h : Int.gcd b P = 1) :
    (∑ c : (ZMod P)ˣ, root P ^ (((c.val.val : ℕ) : ℤ)*a*b)) =
    ∑ c : (ZMod P)ˣ, root P ^ (((c.val.val : ℕ) : ℤ)*a) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hinv : ((b : ZMod P)) * ((Int.gcdA b P : ℤ) : ZMod P) = 1 := by
    have hb := Int.gcd_eq_gcd_ab b P
    rw [h] at hb
    have hc := congrArg (fun t : ℤ => (t : ZMod P)) hb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, Nat.cast_one, Int.cast_one] at hc
    exact hc.symm
  let β : (ZMod P)ˣ := Units.mkOfMulEqOne _ _ hinv
  refine Fintype.sum_equiv (Equiv.mulRight β) _ _ fun c => ?_
  rw [root_eq P hP, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hβ : ((β : (ZMod P)ˣ) : ZMod P) = (b : ZMod P) := rfl
  simp only [Equiv.coe_mulRight, Units.val_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, hβ]
  ring

end GaussVanishing
