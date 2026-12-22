import Lemmas.Relabel

/-! The rational sum `S` splits by the Chinese remainder theorem into a twisted
sum of conductor `w`; the remaining phase is relabelled by `relabel`. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem red_S_eq (a q : ℕ) (hq : 0 < q) (u : ℤ) (v : ℕ) (hv : 0 < v) (k0 : ℤ) (L : ℕ) :
    S a q u v k0 L =
      ∑ k ∈ interval k0 L, root (v*q) ^ ((v : ℤ)*a*k^2 + u*k) := by
  unfold S
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e_div]
  congr 1
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

theorem red_root_split (w M : ℕ) (hw : 0 < w) (hM : 0 < M) (x y : ℤ)
    (hb : (w : ℤ)*y + (M : ℤ)*x = 1) (n : ℤ) :
    root (w*M) ^ n = root w ^ (x*n) * root M ^ (y*n) := by
  rw [← e_div, ← e_div, ← e_div]
  unfold e
  rw [← Complex.exp_add]
  congr 1
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hbR : (w : ℝ)*y + (M : ℝ)*x = 1 := by exact_mod_cast hb
  have : (n : ℝ) / ((w*M : ℕ) : ℝ) = (x*n : ℤ) / (w : ℝ) + (y*n : ℤ) / (M : ℝ) := by
    push_cast
    field_simp
    linear_combination (-(n : ℝ)) * hbR
  rw [this]
  push_cast
  ring

theorem red_gcd_primes (z : ℤ) (n m : ℕ) (hz : Int.gcd z n = 1)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : Int.gcd z m = 1 := by
  show Nat.gcd z.natAbs (m : ℤ).natAbs = 1
  rw [Int.natAbs_natCast]
  refine Nat.coprime_of_dvd fun p hpp h1 h2 => ?_
  have h3 : p ∣ Nat.gcd z.natAbs n := Nat.dvd_gcd h1 (hp p hpp h2)
  have h4 : Nat.gcd z.natAbs n = 1 := by
    have := hz
    unfold Int.gcd at this
    rwa [Int.natAbs_natCast] at this
  rw [h4] at h3
  exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem main_reduction (a q : ℕ) (hq : 0 < q) (ha : Nat.Coprime a q)
    (u : ℤ) (v w : ℕ) (hv : 2 ≤ v) (hu : Int.gcd u v = 1)
    (hd : w ∣ q) (hc : Nat.Coprime w v) (hr : ∀ p : ℕ, p.Prime → p ∣ q/w → p ∣ v)
    (k : ℤ) (L : ℕ) : ∃ U B : ℤ, Int.gcd U w = 1 ∧
    (S a q u v k L = 0 ↔ twistedSum (root (v*(q/w))) U B w k L = 0) := by
  set m := q / w with hm
  set M := v * m with hMdef
  have hvpos : 0 < v := by omega
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hd hq
  have hqwm : q = w * m := (Nat.mul_div_cancel' hd).symm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hqwm; omega
    · exact h0
  have hMpos : 0 < M := Nat.mul_pos hvpos hmpos
  have hwm : Nat.Coprime w m := by
    refine Nat.coprime_of_dvd fun p hpp h1 h2 => ?_
    have h3 : p ∣ Nat.gcd w v := Nat.dvd_gcd h1 (hr p hpp h2)
    rw [Nat.Coprime.gcd_eq_one hc] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
  have hwM : Nat.Coprime w M := Nat.Coprime.mul_right hc hwm
  have hMw : Nat.Coprime M w := hwM.symm
  -- Bezout coefficients
  set y : ℤ := Int.gcdA w M
  set x : ℤ := Int.gcdB w M
  have hb : (w : ℤ)*y + (M : ℤ)*x = 1 := by
    have := Int.gcd_eq_gcd_ab (w : ℤ) (M : ℤ)
    rw [Int.gcd_natCast_natCast, hwM] at this
    exact_mod_cast this.symm
  have hN : v * q = w * M := by rw [hqwm, hMdef]; ring
  -- the quadratic phase
  let Q : ℤ → ℤ := fun k => (v : ℤ)*a*k^2 + u*k
  refine ⟨x*v*a, x*u, ?_, ?_⟩
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    have hx : IsCoprime x (w : ℤ) := ⟨M, y, by linarith⟩
    have hv' : IsCoprime (v : ℤ) (w : ℤ) := Nat.isCoprime_iff_coprime.mpr hc.symm
    have ha' : IsCoprime (a : ℤ) (w : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.coprime_dvd_right hd ha)
    exact (hx.mul_left hv').mul_left ha'
  have hS : S a q u v k L =
      ∑ j ∈ interval k L, root w ^ (x * Q j) * root M ^ (y * Q j) := by
    rw [red_S_eq a q hq u v hvpos k L, hN]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact red_root_split w M hwpos hMpos x y hb _
  have hT : twistedSum (root (v*(q/w))) (x*v*a) (x*u) w k L =
      ∑ j ∈ interval k L, root w ^ (x * Q j) * root M ^ j := by
    rw [twisted_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 2
    unfold quad
    ring
  rw [hS, hT]
  refine relabel (interval k L) (fun j => y * Q j) M w hMpos hwpos hMw
    (fun j => root w ^ (x * Q j)) (fun j _ => root_period w hwpos _) ?_
  intro s t
  refine ⟨y * ((v : ℤ)*a*(s+t) + u), ?_, by ring⟩
  rw [← Int.isCoprime_iff_gcd_eq_one]
  have hy : IsCoprime y (M : ℤ) := ⟨w, x, by linarith⟩
  have hzv : Int.gcd ((v : ℤ)*a*(s+t) + u) v = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hu' : IsCoprime u (v : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hu
    have : (v : ℤ)*a*(s+t) + u = u + (a*(s+t)) * v := by ring
    rw [this]
    exact hu'.add_mul_right_left _
  have hzm : Int.gcd ((v : ℤ)*a*(s+t) + u) m = 1 :=
    red_gcd_primes _ v m hzv (fun p hp h => hr p hp h)
  have hzM : IsCoprime ((v : ℤ)*a*(s+t) + u) (M : ℤ) := by
    rw [hMdef, Nat.cast_mul]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hzv).mul_right
      (Int.isCoprime_iff_gcd_eq_one.mpr hzm)
  exact hy.mul_left hzM

end GaussVanishing
