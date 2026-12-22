import Lemmas.BMass

namespace GaussVanishing

theorem mass_res (p N : ℕ) (a b c : ℤ) (A B T R : ℂ) (ho : Odd N)
    (h : ∀ t, massB p a b A B t = T*atomB p (t+c) - T*R*atomB p (t+c+1))
    (hR : (-R)^N=1) (hA : A^N=1) (hB : B^N= -1)
    (h2 : ∀ t : ℤ, (p:ℤ) ∣ 2*t → (p:ℤ) ∣ t) : (p:ℤ) ∣ a := by
  by_contra ha
  have odd := mass_odd p N a b c A B T R h hR
  have e₁ : A ≠ 0 := fun e => by rw [e,zero_pow ho.pos.ne'] at hA;norm_num at hA
  have e₂ : B ≠ 0 := fun e => by rw [e,zero_pow ho.pos.ne'] at hB;norm_num at hB
  have e₃ : 1-B ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,one_pow] at hB;norm_num at hB
  have e₄ : ¬(p:ℤ) ∣ 0-a := by simpa
  have ha' := atom_zero p a ha
  have hna := atom_zero p (-a) (by simpa)
  have h0 := atom_one p 0 (dvd_zero _)
  by_cases hb : (p:ℤ) ∣ b
  · have hab : ¬(p:ℤ) ∣ a-b := fun h => ha (by simpa using dvd_add h hb)
    have hab' : ¬(p:ℤ) ∣ -a-b := fun h => ha (by simpa using dvd_add h hb)
    have u : massB p a b A B 0 = 1-B := by
      simp only [massB,zero_sub,h0,hna,atom_one p (-b) (dvd_neg.mpr hb),atom_zero _ _ hab'];ring
    have v : massB p a b A B a = -A*(1-B) := by
      simp only [massB,sub_self,zero_sub,h0,ha',atom_one p (-b) (dvd_neg.mpr hb),atom_zero _ _ hab];ring
    have e := odd 0 a e₄ (by rwa [u]) (by rw [v];exact mul_ne_zero (neg_ne_zero.mpr e₁) e₃)
    rw [u,v,mul_pow,ho.neg_pow,hA] at e
    exact (pow_ne_zero N e₃) (by linear_combination e/2)
  have hnb := atom_zero p (-b) (by simpa)
  have va (hab : ¬(p:ℤ) ∣ a-b) : massB p a b A B a = -A := by
    simp only [massB,sub_self,zero_sub,h0,ha',hnb,atom_zero _ _ hab];ring
  have v0 (hab : ¬(p:ℤ) ∣ a+b) : massB p a b A B 0 = 1 := by
    have e : ¬(p:ℤ) ∣ -a-b := by rw [show -a-b= -(a+b) by ring,dvd_neg];exact hab
    simp only [massB,zero_sub,h0,hna,hnb,atom_zero _ _ e];ring
  by_cases hab : (p:ℤ) ∣ a+b
  · have hv : ¬(p:ℤ) ∣ a-b := by
      intro hh
      apply ha; apply h2
      rw [show 2*a=a+b+(a-b) by ring];exact dvd_add hab hh
    have vb : massB p a b A B b = -B := by
      rw [massB,atom_zero p b hb,atom_zero p (b-a) (by rwa [dvd_sub_comm]),sub_self,
        show b-a-b= -a by ring,hna,h0];ring
    have e := odd a b hv (by rw [va hv];exact neg_ne_zero.mpr e₁) (by rw [vb];exact neg_ne_zero.mpr e₂)
    rw [va hv,vb,ho.neg_pow,ho.neg_pow,hA,hB] at e;norm_num at e
  by_cases hv : (p:ℤ) ∣ a-b
  · have vv : massB p a b A B (a+b) = A*B := by
      rw [massB,atom_zero _ _ hab,add_sub_cancel_left,add_sub_cancel_right,sub_self,atom_zero _ _ hb,ha',h0]
      ring
    have e := odd 0 (a+b) (by rw [zero_sub,dvd_neg];exact hab) (by rw [v0 hab];norm_num) (by rw [vv];exact mul_ne_zero e₁ e₂)
    rw [v0 hab,vv,mul_pow,hA,hB] at e;norm_num at e
  have e := odd 0 a e₄ (by rw [v0 hab];norm_num) (by rw [va hv];exact neg_ne_zero.mpr e₁)
  rw [v0 hab,va hv,ho.neg_pow,hA] at e;norm_num at e

theorem mass_adj (p : ℕ) (a b c : ℤ) (A B T R : ℂ)
    (h : ∀ t, massB p a b A B t = T*atomB p (t+c) - T*R*atomB p (t+c+1))
    (hp : ¬(p:ℤ) ∣ 1) (ha : (p:ℤ) ∣ a)
    (hA : 1-A ≠ 0) (hB : 1-B ≠ 0) (hb : B ≠ 0) (hr : R ≠ 0) :
    B=R ∨ R*B=1 := by
  have e (t : ℤ) : massB p a b A B t = (1-A)*(atomB p t-B*atomB p (t-b)) := by
    have he (x : ℤ) : atomB p (x-a) = atomB p x := by
      unfold atomB;simp only [sub_eq_add_neg,dvd_add_left (dvd_neg.mpr ha)]
    rw [massB,show t-a-b=t-b-a by ring,he,he];ring
  have h0 := atom_one p 0 (dvd_zero _)
  by_cases hv : (p:ℤ) ∣ b
  · have em (t : ℤ) : massB p a b A B t = (1-A)*(1-B)*atomB p t := by
      rw [e,show atomB p (t-b)=atomB p t by
        unfold atomB;simp only [sub_eq_add_neg,dvd_add_left (dvd_neg.mpr hv)]]
      ring
    have hT : T ≠ 0 := by
      intro ht
      have he := h 0
      rw [em,h0,mul_one,ht] at he
      exact mul_ne_zero hA hB (by simpa using he)
    have h₁ := h (-c)
    have h₂ := h (-c-1)
    rw [em,neg_add_cancel,zero_add,h0,atom_zero _ _ hp] at h₁
    rw [em,show -c-1+c= -1 by ring,atom_zero p (-1) (by simpa),neg_add_cancel,h0] at h₂
    exfalso
    by_cases hh : (p:ℤ) ∣ -c
    · have h' : ¬(p:ℤ) ∣ -c-1 := fun h => hp (by simpa using dvd_sub hh h)
      rw [atom_zero _ _ h'] at h₂
      exact mul_ne_zero hT hr (by linear_combination h₂)
    · rw [atom_zero _ _ hh] at h₁
      exact hT (by linear_combination -h₁)
  have u : massB p a b A B 0 = 1-A := by
    rw [e,h0,zero_sub,atom_zero p (-b) (by simpa)];ring
  have v : massB p a b A B b = -(1-A)*B := by
    rw [e,atom_zero p b hv,sub_self,h0];ring
  have he := box_pair p a b c A B T R h b 0 (by simpa)
    (by rw [v];exact mul_ne_zero (neg_ne_zero.mpr hA) hb) (by rwa [u])
  rw [u,v] at he
  rcases he with he|he
  · left;apply mul_left_cancel₀ hA;linear_combination -he
  · right;apply mul_left_cancel₀ hA;linear_combination -he

end GaussVanishing
