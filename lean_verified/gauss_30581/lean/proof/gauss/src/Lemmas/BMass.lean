import Lemmas.BBoxFourier

namespace GaussVanishing
open Finset
noncomputable section

def atomB (p : ℕ) (x : ℤ) : ℂ := if (p:ℤ) ∣ x then 1 else 0

def massB (p : ℕ) (a b : ℤ) (A B : ℂ) (t : ℤ) :=
  atomB p t - A*atomB p (t-a) - B*atomB p (t-b) + A*B*atomB p (t-a-b)

theorem box_mass (p : ℕ) (hp : 0 < p) (a b c : ℤ) (A B T R : ℂ)
    (h : ∀ i, (1-A*bChar p i (-a)) * (1-B*bChar p i (-b)) =
      T * bChar p i c * (1-R*bChar p i 1)) (t : ℤ) :
    massB p a b A B t = T*atomB p (t+c) - T*R*atomB p (t+c+1) := by
  have e (i : ℕ) :
      bChar p i t - A*bChar p i (t-a) - B*bChar p i (t-b) + A*B*bChar p i (t-a-b) =
      T*bChar p i (t+c)-T*R*bChar p i (t+c+1) := by
    simp only [sub_eq_add_neg,bChar_add]
    linear_combination bChar p i t * h i
  have g (x : ℤ) : ∑ i ∈ range p, bChar p i x = (p:ℂ)*atomB p x := by
    unfold bChar atomB
    rw [orth p hp]
    split <;> simp
  have hh := sum_congr (s₁:=range p) rfl (fun i _ => e i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,g] at hh
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne')
  unfold massB
  linear_combination hh

theorem box_pair (p : ℕ) (a b c : ℤ) (A B T R : ℂ)
    (h : ∀ t, massB p a b A B t = T*atomB p (t+c) - T*R*atomB p (t+c+1))
    (x y : ℤ) (hd : ¬(p:ℤ) ∣ x-y) (hx : massB p a b A B x ≠ 0)
    (hy : massB p a b A B y ≠ 0) :
    massB p a b A B x = -R*massB p a b A B y ∨
    massB p a b A B y = -R*massB p a b A B x := by
  have sep (z : ℤ) (hx : (p:ℤ) ∣ x+c+z) (hy : (p:ℤ) ∣ y+c+z) : False := by
    apply hd
    rw [show x-y=x+c+z-(y+c+z) by ring];exact dvd_sub hx hy
  rw [h] at hx hy
  rw [h,h]
  unfold atomB at *
  by_cases h₁ : (p:ℤ) ∣ x+c
  · have h₂ : ¬(p:ℤ) ∣ y+c := fun h => sep 0 (by simpa) (by simpa)
    have h₃ : (p:ℤ) ∣ y+c+1 := by by_contra h';simp [h₂,h'] at hy
    have h₄ : ¬(p:ℤ) ∣ x+c+1 := fun h => sep 1 h h₃
    right; simp [h₁,h₂,h₃,h₄];ring
  · have h₄ : (p:ℤ) ∣ x+c+1 := by by_contra h';simp [h₁,h'] at hx
    have h₃ : ¬(p:ℤ) ∣ y+c+1 := sep 1 h₄
    have h₂ : (p:ℤ) ∣ y+c := by by_contra h';simp [h₃,h'] at hy
    left; simp [h₁,h₂,h₃,h₄];ring

theorem atom_zero (p : ℕ) (x : ℤ) (h : ¬(p:ℤ) ∣ x) : atomB p x = 0 := ite_eq_right h
theorem atom_one (p : ℕ) (x : ℤ) (h : (p:ℤ) ∣ x) : atomB p x = 1 := ite_eq_left h

theorem mass_odd (p N : ℕ) (a b c : ℤ) (A B T R : ℂ)
    (h : ∀ t, massB p a b A B t = T*atomB p (t+c) - T*R*atomB p (t+c+1))
    (hR : (-R)^N=1) (x y : ℤ) (hd : ¬(p:ℤ) ∣ x-y)
    (hx : massB p a b A B x ≠ 0) (hy : massB p a b A B y ≠ 0) :
    massB p a b A B x ^ N = massB p a b A B y ^ N := by
  rcases box_pair p a b c A B T R h x y hd hx hy with e|e
  · rw [e,mul_pow,hR,one_mul]
  · rw [e,mul_pow,hR,one_mul]

end
end GaussVanishing
