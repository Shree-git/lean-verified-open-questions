import Lemmas.RatioMax
import Lemmas.BPower

namespace GaussVanishing
open Finset
noncomputable section

def Cyc (N : ℕ) (F : ℤ → ℂ) := ∀ x y : ℤ, (N : ℤ) ∣ x-y → F x = F y

def ft (N : ℕ) (F : ℤ → ℂ) (s : ℤ) :=
  ∑ t ∈ interval 0 N, F t * root N ^ (s*t)

theorem ft_sub (N : ℕ) (F G : ℤ → ℂ) (s : ℤ) :
    ft N (fun t => F t - G t) s = ft N F s - ft N G s := by
  simp only [ft,sub_mul,sum_sub_distrib]

theorem ft_add (N : ℕ) (F G : ℤ → ℂ) (s : ℤ) :
    ft N (fun t => F t + G t) s = ft N F s + ft N G s := by
  simp only [ft,add_mul,sum_add_distrib]

theorem ft_congr (N : ℕ) (hn : 0 < N) (F : ℤ → ℂ) (s t : ℤ) (h : (N : ℤ) ∣ s-t) :
    ft N F s = ft N F t := by
  apply sum_congr rfl
  intro x _
  rw [(root_eq N hn (s*x) (t*x)).mpr (by rw [← sub_mul]; exact dvd_mul_of_dvd_left h _)]

theorem ft_affine (N : ℕ) (hn : 0 < N) (F : ℤ → ℂ) (hf : Cyc N F)
    (s e c : ℤ) (he : (N : ℤ) ∣ e*e-1) :
    ft N (fun t => F (c+e*t)) s = ft N F (e*s) * root N ^ (-(e*s*c)) := by
  have g : Cyc N (fun t => F t * root N ^ (e*s*t)) := by
    intro x y h
    dsimp only
    rw [hf x y h,(root_eq N hn (e*s*x) (e*s*y)).mpr
      (by rw [← mul_sub]; exact dvd_mul_of_dvd_right h _)]
  unfold ft
  rw [← mul_left_inj' (zpow_ne_zero (e*s*c) (b_root_ne N))]
  rw [mul_assoc _ (root N ^ (-(e*s*c))) _,zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ (b_root_ne N)),mul_one,sum_mul]
  dsimp only
  have h (t : ℤ) :
      F (c+e*t) * root N ^ (s*t) * root N ^ (e*s*c) =
      ∑ x ∈ interval 0 N, if (N : ℤ) ∣ x-(c+e*t) then F x * root N ^ (e*s*x) else 0 := by
    rw [b_sel N hn _ g (c+e*t) _ (fun _ => Iff.rfl),mul_assoc,← zpow_add₀ (b_root_ne N)]
    congr 1
    apply (root_eq N hn _ _).mpr
    rw [show s*t+e*s*c-e*s*(c+e*t)=(e*e-1)*(-s*t) by ring]
    exact dvd_mul_of_dvd_left he _
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply b_sel N hn (fun _ => F x * root N ^ (e*s*x)) (fun _ _ _ => rfl) (e*(x-c))
  intro t
  constructor
  · intro hd
    rw [show t-e*(x-c)=(-e)*(x-(c+e*t))-(e*e-1)*t by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left he _)
  · intro hd
    rw [show x-(c+e*t)=(-e)*(t-e*(x-c))-(e*e-1)*(x-c) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left he _)

theorem ft_delta (N : ℕ) (hn : 0 < N) (F : ℤ → ℂ) (hf : Cyc N F)
    (s c : ℤ) :
    ft N (fun t => F t-F (t+c)) s = ft N F s * (1-root N ^ (-(s*c))) := by
  rw [ft_sub,mul_sub,mul_one]
  simpa only [one_mul,add_comm c] using congrArg (fun x => ft N F s - x)
    (ft_affine N hn F hf s 1 c (by simp))

theorem ft_inv_zero (N : ℕ) (hn : 0 < N) (F : ℤ → ℂ) (hf : Cyc N F)
    (s c : ℤ) (h : ∀ t, F t = F (t+c)) (hd : ¬(N : ℤ) ∣ s*c) : ft N F s = 0 := by
  have e := ft_delta N hn F hf s c
  have h0 : (fun t => F t-F (t+c)) = fun _ => 0 := funext fun t => sub_eq_zero.mpr (h t)
  rw [h0,show ft N (fun _ => 0) s = 0 by simp [ft]] at e
  refine (mul_eq_zero.mp e.symm).resolve_right ?_
  intro he
  exact hd (by simpa using ((root_primitive N hn).zpow_eq_one_iff_dvd _).mp (sub_eq_zero.mp he).symm)

def countC (N : ℕ) (a : ℤ) (L : ℕ) (t : ℤ) :=
  ∑ k ∈ interval a L, if (N : ℤ) ∣ k-t then (1:ℂ) else 0

theorem count_cyc (N : ℕ) (a : ℤ) (L : ℕ) : Cyc N (countC N a L) := by
  intro x y h
  apply sum_congr rfl
  intro k _
  simp only [show k-y=k-x+(x-y) by ring,dvd_add_left h]

theorem count_reflect (N : ℕ) (a : ℤ) (L : ℕ) (x : ℤ) :
    countC N a L (dcentre a L-x) = countC N a L x := by
  unfold countC
  rw [← interval_reflect _ a L]
  simp only [show ∀ k, dcentre a L-k-(dcentre a L-x) = -(k-x) by intro k;ring,dvd_neg]

theorem count_ft (N : ℕ) (hn : 0 < N) (L : ℕ) (s : ℤ) :
    ft N (countC N 0 L) s * (1-root N ^ s) = 1-root N ^ (s*L) := by
  have h : ft N (countC N 0 L) s = ∑ k ∈ interval 0 L, root N ^ (s*k) := by
    unfold ft countC
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply b_sel N hn (fun x => root N ^ (s*x)) _ k
    · intro x; rw [dvd_sub_comm]
    · intro x y h
      apply (root_eq _ hn _ _).mpr
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right h _
  rw [h,interval_range]
  simp only [zero_add,zpow_mul,zpow_natCast,geom_sum_mul_neg]

end
end GaussVanishing
