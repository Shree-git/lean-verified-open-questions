import Lemmas.BTwoFibre
import Lemmas.BGrid
import Lemmas.RepeatA

namespace GaussVanishing
open Finset
noncomputable section

structure Face (m P R d x X y Y : ℤ) : Prop where
  mX : m ∣ X-x
  my : m ∣ y-x
  mY : m ∣ Y-y
  pX : P ∣ X+x-d
  rX : R ∣ X+x-d
  py : P ∣ y+x-d
  ry : R ∣ y-x
  pY : P ∣ Y+y-d
  rY : R ∣ Y+y-d

structure BData where
  s : ℕ
  p : ℕ
  r : ℕ
  e : ℕ
  f : ℕ
  u : ℤ
  b : ℤ
  d : ℤ
  S : Finset ℤ
  hp : p.Prime
  hr : r.Prime
  he : 1 ≤ e
  hf : 1 ≤ f
  op : Odd p
  or' : Odd r
  hm : Even (2^s)
  cp : Nat.Coprime (2^s*r^f) (p^e)
  cr : Nat.Coprime (2^s) (r^f)
  hyp : (2 ≤ s ∧ Odd u ∧ Odd b) ∨ (s = 1 ∧ Even u ∧ Odd b)
  up : ¬(p:ℤ) ∣ u
  ur : ¬(r:ℤ) ∣ u
  od : Odd d
  dm : ((2^s:ℕ):ℤ) ∣ u*d+b-↑(2^s/2:ℕ)
  dp : ((p^e:ℕ):ℤ) ∣ u*d+b
  dr : ((r^f:ℕ):ℤ) ∣ u*d+b
  fib : ∀ x : ℤ, fibre S (quad u b) (phase 1 u b (2^s*r^f)) (p^e) x = 0

namespace BData
variable (B : BData)
abbrev m := 2^B.s
abbrev P := B.p^B.e
abbrev R := B.r^B.f
abbrev W := B.m*B.R*B.P
abbrev C := centreSet B.S B.W B.d
abbrev U (x : ℤ) := oddSet B.S B.P B.u B.b x
abbrev V (x : ℤ) := oddSet (B.U x) B.R B.u B.b x
abbrev Z (x : ℤ) := centreSet (B.V x) B.m B.d x
abbrev good (x : ℤ) := (B.e=1 ∨ ¬(B.p:ℤ) ∣ 2*x-B.d) ∧ (B.f=1 ∨ ¬(B.r:ℤ) ∣ 2*x-B.d)

theorem face_sum (x X y Y : ℤ) (F : Face B.m B.P B.R B.d x X y Y) (hx : B.good x) :
    B.C x + B.C X + (B.C y + B.C Y) =
    oddMult B.P B.d x * (oddMult B.R B.d x * B.Z x) := by
  have h₁ : (B.m:ℤ) ∣ Y-x := by
    rw [show Y-x=Y-y+(y-x) by ring];exact dvd_add F.mY F.my
  have h₂ : (B.R:ℤ) ∣ Y+x-B.d := by
    rw [show Y+x-B.d=Y+y-B.d-(y-x) by ring];exact dvd_sub F.rY F.ry
  have h₃ : (B.P:ℤ) ∣ Y-x := by
    rw [show Y-x=Y+y-B.d-(y+x-B.d) by ring];exact dvd_sub F.pY F.py
  have h₄ : (B.m:ℤ) ∣ X-Y := by
    rw [show X-Y=X-x-(Y-x) by ring];exact dvd_sub F.mX h₁
  have h₅ : (B.R:ℤ) ∣ X-Y := by
    rw [show X-Y=X+x-B.d-(Y+x-B.d) by ring];exact dvd_sub F.rX h₂
  have h₆ : (B.P:ℤ) ∣ X+Y-B.d := by
    rw [show X+Y-B.d=X+x-B.d+(Y-x) by ring];exact dvd_add F.pX h₃
  have hc : IsCoprime (B.m:ℤ) (B.R:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa using B.cr
  have H (t w : ℤ) (ht : (B.P:ℤ) ∣ t-x) (hm : (B.m:ℤ) ∣ w-t) (hr : (B.R:ℤ) ∣ w-t)
      (hp : (B.P:ℤ) ∣ w+t-B.d) :
      oddMult B.P B.d x * centreSet (B.U x) (B.m*B.R) B.d t = B.C t + B.C w := by
    have ht' : (B.p:ℤ) ∣ t-x :=
      (show (B.p:ℤ) ∣ (B.P:ℤ) by exact_mod_cast dvd_pow_self B.p (Nat.ne_of_gt B.he)).trans ht
    have he : B.e=1 ∨ ¬(B.p:ℤ) ∣ 2*t-B.d := hx.1.imp_right fun h h' => h (by
      rw [show 2*x-B.d=2*t-B.d-2*(t-x) by ring]
      exact dvd_sub h' (dvd_mul_of_dvd_right ht' _))
    have eq : oddMult B.P B.d t = oddMult B.P B.d x := by
      unfold oddMult
      simp only [show 2*t-B.d=2*x-B.d+2*(t-x) by ring,dvd_add_left (dvd_mul_of_dvd_right ht 2)]
    have h := odd_centres B.S (B.m*B.R) B.p B.e B.hp B.he B.op (B.hm.mul_right B.R)
      B.cp B.u B.b B.d t w B.up B.dp he (by rw [Nat.cast_mul];exact hc.mul_dvd hm hr) hp
    rw [eq,oddSet_eq _ _ _ _ _ _ ht] at h
    exact h
  have h := odd_centres (B.U x) B.m B.r B.f B.hr B.hf B.or' B.hm B.cr B.u B.b B.d x Y
    B.ur B.dr hx.2 h₁ h₂
  unfold Z V
  rw [h,mul_add,H x y (by simp) F.my F.ry F.py,H Y X h₃ h₄ h₅ h₆]
  ring

theorem split (x : ℤ) :
    ∑ k ∈ B.U x, root B.m ^ quad B.u B.b k * root B.R ^ quad B.u B.b k = 0 := by
  have h := B.fib (quad B.u B.b x)
  rw [mul_comm (2^B.s)] at h
  have hv := split_zero (B.U x) (quad B.u B.b) (fun k => (1:ℂ)^k) B.R B.m 1
    (pow_pos B.hr.pos _) (by unfold m;positivity) one_pos B.cr.symm (by simp)
    (by simp) h
  simpa only [one_zpow,one_mul] using hv

theorem z_zero (x : ℤ) (hf : B.f = 1) : B.Z x = 0 := by
  have h := B.split x
  have hc := B.cr
  unfold R at h
  rw [hf,pow_one] at h hc
  have e := simple_units (B.U x) (fun k => root B.m ^ quad B.u B.b k) B.u B.b B.r B.m B.hr
    (by have := B.hr.odd_iff.mp B.or';omega) B.ur (by unfold m;positivity) hc.symm
    (fun k _ => root_period _ (by unfold m;positivity) _) h (quad B.u B.b x)
  have he : ∑ k ∈ B.V x, root B.m ^ quad B.u B.b k = ∑ k ∈ (∅ : Finset ℤ), root B.m ^ quad B.u B.b k := by
    unfold V R
    rw [hf,pow_one,sum_empty];exact e
  have hh := b_count B.s B.u B.b B.d B.hyp B.od B.dm (B.V x) ∅ he x
  exact hh.trans (by simp [centreSet,signedSet,countSet])

theorem z_shift (x t : ℤ) (hm : (B.m:ℤ) ∣ t-x) (hp : (B.P:ℤ) ∣ t-x)
    (hr : (B.r:ℤ)^(B.f-1) ∣ t-x) : B.Z x = B.Z t := by
  have h := B.split x
  have e : B.R=B.r^(B.f-1+1) := by rw [Nat.sub_add_cancel B.hf]
  rw [e] at h
  have hc : Nat.Coprime B.r B.m := B.cr.symm.of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt B.hf))
  have he := lift_eq (B.U x) (quad B.u B.b) (fun k => root B.m ^ quad B.u B.b k)
    B.r (B.f-1) B.m B.hr (by unfold m;positivity) hc
    (fun k _ => root_period _ (by unfold m;positivity) _) h (quad B.u B.b x) (quad B.u B.b t)
    (quad_dvd _ _ _ _ _ (dvd_sub_comm.mp hr))
  rw [← e] at he
  have h₁ : ∑ k ∈ B.V x, root B.m ^ quad B.u B.b k = ∑ k ∈ B.V t, root B.m ^ quad B.u B.b k := by
    unfold V U
    rw [oddSet_eq B.S B.P B.u B.b x t hp]
    exact he
  have hh := b_count B.s B.u B.b B.d B.hyp B.od B.dm (B.V x) (B.V t) h₁ x
  refine hh.trans ?_
  unfold Z centreSet signedSet
  congr 2 <;> apply countSet_congr <;> first | simpa using hm | simpa using dvd_sub_comm.mp hm

theorem face_shift (x X y Y t T z Z' : ℤ)
    (F : Face B.m B.P B.R B.d x X y Y) (G : Face B.m B.P B.R B.d t T z Z')
    (hx : B.good x) (ht : B.good t) (hm : (B.m:ℤ) ∣ t-x) (hp : (B.P:ℤ) ∣ t-x)
    (hr : (B.r:ℤ)^(B.f-1) ∣ t-x) :
    B.C x + B.C X + (B.C y + B.C Y) = B.C t + B.C T + (B.C z + B.C Z') := by
  rw [B.face_sum _ _ _ _ F hx,B.face_sum _ _ _ _ G ht]
  by_cases hf : B.f=1
  · rw [B.z_zero x hf,B.z_zero t hf];ring
  have eq : oddMult B.P B.d t = oddMult B.P B.d x := by
    unfold oddMult
    simp only [show 2*t-B.d=2*x-B.d+2*(t-x) by ring,dvd_add_left (dvd_mul_of_dvd_right hp 2)]
  rw [eq,oddMult_one B.r B.f B.hf B.d x (hx.2.resolve_left hf),
    oddMult_one B.r B.f B.hf B.d t (ht.2.resolve_left hf),B.z_shift x t hm hp hr]

end BData
end
end GaussVanishing
