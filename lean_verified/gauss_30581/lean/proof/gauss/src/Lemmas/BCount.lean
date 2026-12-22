import Lemmas.BPower
import Lemmas.PeriodA

namespace GaussVanishing
open Finset
noncomputable section

def countSet (S : Finset ℤ) (m : ℕ) (x : ℤ) :=
  ∑ k ∈ S, if (m:ℤ) ∣ k-x then (1:ℂ) else 0
def signedSet (S : Finset ℤ) (m : ℕ) (x : ℤ) :=
  countSet S m x - countSet S m (x+↑(m/2:ℕ))
def centreSet (S : Finset ℤ) (m : ℕ) (d x : ℤ) :=
  signedSet S m x - signedSet S m (d-x)

theorem countSet_congr (S : Finset ℤ) (m : ℕ) (x y : ℤ) (h : (m:ℤ) ∣ x-y) :
    countSet S m x = countSet S m y := by
  apply sum_congr rfl
  intro k _
  simp only [show k-y=k-x+(x-y) by ring,dvd_add_left h]

theorem count_lift (j : ℕ) (f : ℤ → ℤ) (S T : Finset ℤ)
    (he : ∑ k ∈ S, root (2^(j+1))^f k = ∑ k ∈ T, root (2^(j+1))^f k)
    (x y : ℤ) (hd : (2:ℤ)^j ∣ x-y) :
    fibre S f (fun _ => 1) (2^(j+1)) x - fibre S f (fun _ => 1) (2^(j+1)) y =
    fibre T f (fun _ => 1) (2^(j+1)) x - fibre T f (fun _ => 1) (2^(j+1)) y := by
  let m := 2^(j+1)
  have hm : 0 < m := by unfold m;positivity
  have h2 : Even m := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : j+1 ≠ 0))
  apply mul_left_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne')
  rw [mul_sub,mul_sub,← invert_freq _ _ _ m hm,← invert_freq _ _ _ m hm,
    ← invert_freq _ _ _ m hm,← invert_freq _ _ _ m hm,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : 2 ∣ i
  · have h : root m ^ ((i:ℤ)*(-x)) = root m ^ ((i:ℤ)*(-y)) := by
      apply (root_eq m hm _ _).mpr
      obtain ⟨a,ha⟩ := hd
      obtain ⟨b,rfl⟩ := hi
      refine ⟨-(b:ℤ)*a,?_⟩
      unfold m; push_cast; rw [pow_succ]
      linear_combination -2*(b:ℤ)*ha
    rw [h,sub_self,sub_self]
  have ho := Nat.not_even_iff_odd.mp (fun h => hi h.two_dvd)
  let g := fun k : ℤ => root m ^ f k
  let F : ℤ ⊕ ℤ → ℂ := Sum.elim g (fun k => -g k)
  have hv (k) (_ : k ∈ S.disjSum T) : F k ^ m = 1 := by
    cases k <;> simp only [F,Sum.elim_inl,Sum.elim_inr,g,h2.neg_pow,root_period m hm]
  have hz : ∑ k ∈ S.disjSum T, F k = 0 := by
    simp only [sum_disjSum,F,Sum.elim_inl,Sum.elim_inr,sum_neg_distrib,← sub_eq_add_neg]
    exact sub_eq_zero.mpr he
  have h := power_zero _ F m i hm ((Nat.coprime_two_right.mpr ho).pow_right _) hv hz
  simp only [sum_disjSum,F,Sum.elim_inl,Sum.elim_inr,ho.neg_pow,sum_neg_distrib,
    ← sub_eq_add_neg,sub_eq_zero,g] at h
  simp only [freq,one_mul,h]

theorem count_two (j : ℕ) (u b d : ℤ) (hu : Odd u) (hb : Odd b)
    (hdm : ((2^(j+2):ℕ):ℤ) ∣ u*d+b-↑(2^(j+2)/2:ℕ)) (S : Finset ℤ) (x : ℤ) :
    fibre S (quad u b) (fun _ => 1) (2^(j+2)) (quad u b x) =
    countSet S (2^(j+2)) x + countSet S (2^(j+2)) (d-x+↑(2^(j+2)/2:ℕ)) := by
  let m := 2^(j+2)
  let H := ((m/2:ℕ):ℤ)
  have em : (m:ℤ) = 2*H := by
    have h : 2 ∣ m := dvd_pow_self 2 (by omega : j+2 ≠ 0)
    unfold H; omega
  have ep : (m:ℤ) = 2^(j+2) := by unfold m;push_cast;rfl
  obtain ⟨v,hv⟩ := hu
  obtain ⟨w,hw⟩ := hb
  have hc := b_odd_cop u ⟨v,hv⟩ (j+2)
  rw [← ep] at hc
  have eq (k : ℤ) : (m:ℤ) ∣ u*(k+x)+b ↔ (m:ℤ) ∣ k-(d-x+H) := by
    obtain ⟨r,hr⟩ := hdm
    change u*d+b-H=(m:ℤ)*r at hr
    rw [show u*(k+x)+b = (k-(d-x+H))*u + m*(r+v+1) by
      linear_combination hr + H*hv - (v+1)*em,dvd_add_left (dvd_mul_right _ _)]
    exact ⟨hc.symm.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  unfold fibre countSet
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  change (if (m:ℤ) ∣ quad u b k-quad u b x then (1:ℂ) else 0) =
    (if (m:ℤ) ∣ k-x then 1 else 0)+(if (m:ℤ) ∣ k-(d-x+H) then 1 else 0)
  simp only [← eq k,quad_diff]
  have odd : Odd ((k-x)+(u*(k+x)+b)) :=
    ⟨k+v*(k+x)+w,by rw [hv,hw];ring⟩
  have hn (a : ℤ) (ha : Odd a) : ¬(m:ℤ) ∣ a := fun h =>
    Int.not_even_iff_odd.mpr ha (even_iff_two_dvd.mpr ((show (2:ℤ) ∣ m from ⟨H,em⟩).trans h))
  rcases Int.even_or_odd (k-x) with h|h
  · have ho : Odd (u*(k+x)+b) := by simpa using odd.sub_even h
    have he := (b_odd_cop _ ho (j+2)).symm
    rw [← ep] at he
    simp only [ite_eq_right (hn _ ho),add_zero,show (m:ℤ) ∣ (k-x)*(u*(k+x)+b) ↔
      (m:ℤ) ∣ k-x from ⟨he.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩]
  · have he := (b_odd_cop _ h (j+2)).symm
    rw [← ep] at he
    simp only [ite_eq_right (hn _ h),zero_add,show (m:ℤ) ∣ (k-x)*(u*(k+x)+b) ↔
      (m:ℤ) ∣ u*(k+x)+b from ⟨he.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩]

theorem b_count (s : ℕ) (u b d : ℤ)
    (hyp : (2 ≤ s ∧ Odd u ∧ Odd b) ∨ (s = 1 ∧ Even u ∧ Odd b))
    (hd : Odd d) (hdm : ((2^s:ℕ):ℤ) ∣ u*d+b-↑(2^s/2:ℕ)) (S T : Finset ℤ)
    (he : ∑ k ∈ S, root (2^s)^quad u b k = ∑ k ∈ T, root (2^s)^quad u b k) (x : ℤ) :
    centreSet S (2^s) d x = centreSet T (2^s) d x := by
  rcases hyp with ⟨hs,hu,hb⟩|⟨rfl,hu,hb⟩
  · obtain ⟨j,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
    let H := ((2^(j+2)/2:ℕ):ℤ)
    have eq : H = 2^(j+1) := by unfold H; rw [pow_succ _ (j+1),Nat.mul_div_cancel _ (by decide : 0<2)];push_cast;rfl
    have h := count_lift (j+1) (quad u b) S T he (quad u b x) (quad u b (x+H))
      (quad_dvd _ _ _ _ _ (by rw [← eq];simp))
    have f (U : Finset ℤ) :
        fibre U (quad u b) (fun _ => 1) (2^(j+2)) (quad u b x) -
        fibre U (quad u b) (fun _ => 1) (2^(j+2)) (quad u b (x+H)) =
          centreSet U (2^(j+2)) d x := by
      rw [count_two j u b d hu hb hdm,count_two j u b d hu hb hdm]
      change countSet U _ x + countSet U _ (d-x+H) -
        (countSet U _ (x+H) + countSet U _ (d-(x+H)+H)) = _
      rw [show d-(x+H)+H=d-x by ring]
      unfold centreSet signedSet
      unfold H
      ring
    exact (f S).symm.trans (h.trans (f T))
  · have h := count_lift 0 (quad u b) S T he x (x+1) (by simp)
    norm_num at h ⊢
    obtain ⟨v,hv⟩ := hu
    obtain ⟨w,hw⟩ := hb
    obtain ⟨r,hr⟩ := hd
    have f (U : Finset ℤ) (y : ℤ) :
        fibre U (quad u b) (fun _ => 1) 2 y = countSet U 2 y := by
      unfold fibre countSet
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      have hq : quad u b k - y = k-y+2*(v*k^2+w*k) := by unfold quad;rw [hv,hw];ring
      simp only [hq,Nat.cast_ofNat,dvd_add_left (dvd_mul_right _ _)]
    have g (U : Finset ℤ) :
        centreSet U 2 d x = 2*(countSet U 2 x-countSet U 2 (x+1)) := by
      unfold centreSet signedSet
      norm_num
      rw [countSet_congr U 2 (d-x) (x+1) (by omega),
        countSet_congr U 2 (d-x+1) x (by omega)]
      ring
    rw [f,f,f,f] at h
    rw [g,g,h]

end
end GaussVanishing
