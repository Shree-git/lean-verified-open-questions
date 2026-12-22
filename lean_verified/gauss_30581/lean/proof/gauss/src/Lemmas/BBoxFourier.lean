import Lemmas.BGrid
import Lemmas.BSuff

namespace GaussVanishing
open Finset
noncomputable section

def bChar (p : ℕ) (i : ℕ) (x : ℤ) := root p ^ ((i:ℤ)*x)

theorem bChar_add (p i : ℕ) (x y : ℤ) : bChar p i (x+y) = bChar p i x * bChar p i y := by
  unfold bChar
  rw [mul_add,zpow_add₀ (b_root_ne _)]

theorem bChar_zero (p i : ℕ) (x : ℤ) (hx : (p:ℤ) ∣ x) (hp : 0 < p) :
    bChar p i x = 1 :=
  ((root_primitive p hp).zpow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right hx _)

theorem bChar_lift (p N i : ℕ) (hp : 0 < p) (hn : 0 < N) (hd : p ∣ N)
    (x : ℤ) :
    root (2*N) ^ ((1+((2*(N/p):ℕ):ℤ)*i)*x) = root (2*N)^x * bChar p i x := by
  have hm : 0 < 2*(N/p) := Nat.mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
  have h : 2*N=p*(2*(N/p)) := by rw [mul_left_comm p 2,Nat.mul_div_cancel' hd]
  rw [add_mul,one_mul,zpow_add₀ (b_root_ne _),mul_assoc,root_nat_mul]
  congr 1
  rw [h,scale_down p _ hm];rfl

theorem box_ft (N l : ℕ) (a b s : ℤ) (hn : 0 < N) :
    ft (2*N) (tripleC (2*N) l a b) s * (1-root (2*N)^s) =
      (1-root (2*N)^(s*l)) * (1-root (2*N)^(s*(-(N:ℤ)))) *
      (1-root (2*N)^(s*(-a))) * (1-root (2*N)^(s*(-b)) ) := by
  have h := count_cyc (2*N) 0 l
  have hn' : 0 < 2*N := by omega
  have h₁ (F : ℤ → ℂ) (hf : Cyc (2*N) F) (c : ℤ) :
      ft (2*N) (changeC F c) s = ft (2*N) F s * (1-root (2*N)^(s*(-c))) := by
    rw [mul_neg];exact ft_delta _ hn' F hf s c
  unfold tripleC
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2),h₁ _ (change_cyc (change_cyc h _) _),
    h₁ _ (change_cyc h _),h₁ _ h,← count_ft _ hn' l s]
  ring

theorem box_char (p N l : ℕ) (a b c : ℤ) (hp : 0 < p) (hn : 0 < N) (hd : p ∣ N)
    (hl : p ∣ l) (hne : ¬N ∣ l)
    (hs : ∀ t, tripleC (2*N) l a b t ≠ 0 → (p:ℤ) ∣ t-c) :
    ∃ T : ℂ, ∀ i : ℕ,
      (1-root (2*N)^(-a)*bChar p i (-a)) * (1-root (2*N)^(-b)*bChar p i (-b)) =
      T * bChar p i c * (1-root (2*N)*bChar p i 1) := by
  let K := 2*N
  let F := tripleC (2*N) l a b
  let R := root (2*N)
  have ne : 1-R^(l:ℤ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have := ((root_primitive (2*N) (by omega)).zpow_eq_one_iff_dvd _).mp h.symm
    exact hne ((dvd_mul_left _ _).trans (Int.natCast_dvd_natCast.mp this))
  let C := (1-R^(l:ℤ))*(1-R^(-(N:ℤ)))
  have hC : C ≠ 0 := by
    unfold C
    apply mul_ne_zero ne
    unfold R
    rw [zpow_neg,b_root_half' N hn];norm_num
  refine ⟨ft K F 1/C,fun i => ?_⟩
  let s := (1+((2*(N/p):ℕ):ℤ)*i)
  have hv : ft K F s = ft K F 1*bChar p i c := by
    unfold ft
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases ht : F t = 0
    · simp [ht]
    have e : bChar p i t = bChar p i c := by
      rw [show t=t-c+c by ring,bChar_add,bChar_zero p i _ (hs t ht) hp,one_mul]
    rw [one_mul,mul_assoc,bChar_lift p N i hp hn hd t,e]
  have h := box_ft N l a b s hn
  rw [hv,show root (2*N)^s = R*bChar p i 1 by
        simpa only [mul_one,zpow_one] using bChar_lift p N i hp hn hd 1,
    bChar_lift p N i hp hn hd,bChar_lift p N i hp hn hd,bChar_lift p N i hp hn hd,
    bChar_lift p N i hp hn hd,bChar_zero p i _ (Int.natCast_dvd_natCast.mpr hl) hp,
    bChar_zero p i _ (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd)) hp,mul_one,mul_one] at h
  apply mul_left_cancel₀ hC
  rw [show C*((ft K F 1/C)*bChar p i c*(1-R*bChar p i 1)) =
    ft K F 1*bChar p i c*(1-R*bChar p i 1) by field_simp,h]
  unfold C R;ring

end
end GaussVanishing
