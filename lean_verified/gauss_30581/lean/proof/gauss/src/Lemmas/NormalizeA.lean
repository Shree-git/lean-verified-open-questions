import Lemmas.EdgesA

namespace GaussVanishing
open Finset

variable {K : Type} [Field K]

theorem slice_nonzero (w P : ℕ) (hw : 0 < w) (hp : 3 ≤ P)
    (hc : Nat.Coprime P w) (a : ℤ) (L : ℕ) (hl : 2*L ≤ P*w) (z : K) (hz : IsPrimitiveRoot z P) (x : ℤ)
    (hx : firstAt w a x < a+L) : slice w a L z x ≠ 0 := by
  have hn := (hz.isUnit (by omega)).ne_zero
  intro he
  have e := slice_formula w hw a L z hn x
  rw [he, mul_zero, eq_comm, sub_eq_zero] at e
  obtain ⟨h₁,-,h₃⟩ := first_bounds w hw a x
  obtain ⟨h₄,h₅,h₆⟩ := first_bounds w hw (a+L) x
  have hd : (P : ℤ) ∣ firstAt w (a+L) x-firstAt w a x := by
    rw [← hz.zpow_eq_one_iff_dvd, zpow_sub₀ hn,e,div_self (zpow_ne_zero _ hn)]
  have hw' : (w : ℤ) ∣ firstAt w (a+L) x-firstAt w a x := by
    simpa using dvd_sub h₆ h₃
  have hlt : L+w ≤ P*w := by nlinarith
  have hboth : P*w ∣ (firstAt w (a+L) x-firstAt w a x).natAbs :=
    hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp hw')
  have := Nat.le_of_dvd (by omega) hboth
  omega

theorem slice_full (w P : ℕ) (hw : 0 < w) (hp : 3 ≤ P) (hc : Nat.Coprime P w)
    (a : ℤ) (L : ℕ) (hl : P*w ∣ L) (z : K) (hz : IsPrimitiveRoot z P) (x : ℤ) :
    slice w a L z x = 0 := by
  have hn := (hz.isUnit (by omega)).ne_zero
  have hne := (hz.pow_of_coprime w hc.symm).ne_one (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds w hw a x
  have hwt : (w : ℤ) ∣ L := by exact_mod_cast (dvd_mul_left w P).trans hl
  have hpt : (P : ℤ) ∣ L := by exact_mod_cast (dvd_mul_right P w).trans hl
  have he : firstAt w (a+L) x = firstAt w a x + L := by
    apply first_eq w hw _ _ _ (by omega) (by omega)
    convert dvd_add h₃ hwt using 1
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [mul_zero, slice_formula w hw a L z hn, he, zpow_add₀ hn,
    (hz.zpow_eq_one_iff_dvd _).mpr hpt, mul_one, sub_self]

def Paired (p w : ℕ) (a : ℤ) (L : ℕ) (z : K) : Prop :=
  (∀ x : ℤ, ¬(p : ℤ) ∣ x → slice w a L z x + slice w a L z (-x) = 0) ∧
  (w = p → slice w a L z 0 = 0)

theorem paired_add (p w : ℕ) (a : ℤ) (L M : ℕ) (z : K)
    (ht : Paired p w a (L+M) z) :
    Paired p w a L z ↔ Paired p w (a+L) M z := by
  constructor
  · intro h
    constructor
    · intro x hx
      have he := ht.1 x hx
      rw [slice_add, slice_add] at he
      linear_combination he - h.1 x hx
    · intro he
      have hz := ht.2 he
      rwa [slice_add, h.2 he, zero_add] at hz
  · intro h
    constructor
    · intro x hx
      have he := ht.1 x hx
      rw [slice_add, slice_add] at he
      linear_combination he - h.1 x hx
    · intro he
      have hz := ht.2 he
      rwa [slice_add, h.2 he, add_zero] at hz

theorem normalize_pair (p h P : ℕ) (hp : 0 < p) (hh : 0 < h)
    (hP : 3 ≤ P) (hc : Nat.Coprime P (p*h)) (z : K) (hz : IsPrimitiveRoot z P)
    (a : ℤ) (L : ℕ) (hl : P*h ∣ L) (he : Paired p (p*h) a L z)
    (hne : ¬P*(p*h) ∣ L) :
    ∃ b : ℤ, ∃ r : ℕ, P*h ≤ r ∧ 2*r ≤ P*(p*h) ∧ P*h ∣ r ∧ Paired p (p*h) b r z := by
  let W := P*(p*h)
  have hw := Nat.mul_pos hp hh
  have hW : 0 < W := Nat.mul_pos (by omega) hw
  have full (b : ℤ) (n : ℕ) (hn : W ∣ n) : Paired p (p*h) b n z := by
    have hs := slice_full _ _ hw hP hc b n hn z hz
    exact ⟨fun x _ => by rw [hs,hs,zero_add], fun _ => hs 0⟩
  let r := L % W
  let t := W * (L/W)
  have ht : t+r = L := Nat.div_add_mod L W
  have hr : r < W := Nat.mod_lt _ hW
  have hr' : 0 < r := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hne)
  have hd : P*h ∣ W := ⟨p, by unfold W; ring⟩
  have htr : P*h ∣ t+r := by rwa [ht]
  have hdr : P*h ∣ r := (Nat.dvd_add_right (show P*h ∣ t from hd.trans (dvd_mul_right W (L/W)))).mp htr
  have hp' := (paired_add p (p*h) a t r z (by rwa [ht])).mp (full _ _ (dvd_mul_right _ _))
  by_cases hsmall : 2*r ≤ W
  · exact ⟨a+t,r,Nat.le_of_dvd hr' hdr,hsmall,hdr,hp'⟩
  · have hd' : P*h ∣ W-r := Nat.dvd_sub hd hdr
    have hpair := (paired_add p (p*h) (a+t) r (W-r) z (full _ _ (by
      rw [Nat.add_sub_of_le hr.le]))).mp hp'
    exact ⟨a+t+r,W-r,Nat.le_of_dvd (by omega) hd',show 2*(W-r) ≤ W by omega,hd',hpair⟩

end GaussVanishing
