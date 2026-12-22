import Lemmas.BOneRuns
import Lemmas.BTwoFibre

namespace GaussVanishing

theorem one_grid (M N l : ℕ) (hm : 0 < M) (a d i u r t : ℤ)
    (hi : 0 ≤ i) (hi' : i < M) (hr : 0 ≤ r) (hr' : r < M)
    (he : dcentre a (M*l)-d+i=M*u+r) :
    centreC (M*(2*N)) a (M*l) d (a+i+M*t) = changeC (signedC (2*N) 0 l) u t := by
  have h (x z : ℤ) (hx : 0 ≤ x) (hx' : x < M) :
      signedC (M*(2*N)) a (M*l) (a+x+M*z) = signedC (2*N) 0 l z := by
    unfold signedC changeC
    rw [count_progression M (2*N) l hm _ _ _ hx hx',Nat.mul_div_assoc M (dvd_mul_right 2 N),
      Nat.cast_mul,add_assoc,← mul_add,count_progression M (2*N) l hm _ _ _ hx hx']
  unfold centreC
  rw [show d-(a+i+M*t)=dcentre a (M*l)-(a+r+M*(t+u)) by linear_combination -he,
    signed_reflect _ ((even_two.mul_right N).mul_left M),h i t hi hi',h r _ hr hr']
  rfl

theorem one_pair (M N l : ℕ) (hm : 0 < M) (a d i u r C t : ℤ)
    (hi : 0 ≤ i) (hi' : i < M) (hr : 0 ≤ r) (hr' : r < M)
    (he : dcentre a (M*l)-d+i=M*u+r) :
    centreC (M*(2*N)) a (M*l) d (a+i+M*t) +
    centreC (M*(2*N)) a (M*l) d (a+i+M*(C-t)) = tripleC (2*N) l u (l-1-C-u) t := by
  rw [one_grid M N l hm a d i u r _ hi hi' hr hr' he,one_grid M N l hm a d i u r _ hi hi' hr hr' he]
  change _ + _ = changeC (changeC (signedC (2*N) 0 l) u) (l-1-C-u) t
  unfold changeC
  rw [← signed_reflect (2*N) (even_two.mul_right N) 0 l (C-t),
    ← signed_reflect (2*N) (even_two.mul_right N) 0 l (C-t+u),
    show dcentre 0 l-(C-t)=t+((l:ℤ)-1-C-u)+u by unfold dcentre;ring,
    show dcentre 0 l-(C-t+u)=t+((l:ℤ)-1-C-u) by unfold dcentre;ring]
  ring

def oneLaw (M N p j l : ℕ) (a d : ℤ) : Prop :=
  ∀ x y : ℤ, (2*(M:ℤ)) ∣ y-x → (N:ℤ) ∣ y+x-d →
    (j=0 ∨ ¬(p:ℤ) ∣ 2*x-d) →
    centreC (M*(2*N)) a (M*l) d x + centreC (M*(2*N)) a (M*l) d y = 0

theorem triple_swap (N l : ℕ) (u v t : ℤ) :
    tripleC N l u v t = tripleC N l v u t := by
  change changeC (changeC (signedC N 0 l) u) v t = changeC (changeC (signedC N 0 l) v) u t
  unfold changeC
  rw [show t+v+u=t+u+v by ring]
  ring

theorem one_rule (M N p j l : ℕ) (a d : ℤ) (hm : 0 < M) (hp : p.Prime) (ho : Odd p)
    (hn : N=p^(j+1)) (hl : Even l) (hd : N/p ∣ l) (hne : ¬N ∣ l)
    (hc : IsCoprime (2*(M:ℤ)) N) (law : oneLaw M N p j l a d) :
    RunRule N p M (dcentre a (M*l)-d) := by
  intro i u r hi hi' hr hr' e
  have hpn : (p:ℤ) ∣ N := by exact_mod_cast (hn ▸ dvd_pow_self _ (by omega : j+1 ≠ 0) : p ∣ N)
  obtain ⟨x,y,eq⟩ := hc
  let k := d-2*a-2*i
  let C := 2*x*k
  let c := x*k
  have hC : (N:ℤ) ∣ 2*a+2*i+M*C-d := by
    refine ⟨-y*k,?_⟩
    unfold C k
    linear_combination (d-2*a-2*i)*eq
  let v := (l:ℤ)-1-C-u
  have hs (t : ℤ) (h : tripleC (2*N) l u v t ≠ 0) : j ≠ 0 ∧ (p:ℤ) ∣ t-c := by
    have hv : ¬(j=0 ∨ ¬(p:ℤ) ∣ 2*(a+i+M*t)-d) := by
      intro hv
      apply h
      rw [show v=(l:ℤ)-1-C-u by rfl,← one_pair M N l hm a d i u r C t hi hi' hr hr' e]
      apply law _ _ _ _ hv
      · exact ⟨x*k-t,by unfold C;ring⟩
      · rw [show a+i+M*(C-t)+(a+i+M*t)-d=2*a+2*i+M*C-d by ring];exact hC
    refine ⟨(not_or.mp hv).1,?_⟩
    have h₁ := not_not.mp (not_or.mp hv).2
    have h₂ : (p:ℤ) ∣ 2*(M:ℤ)*(t-c) := by
      rw [show 2*(M:ℤ)*(t-c)=2*(a+i+M*t)-d-(2*a+2*i+M*C-d) by unfold C c;ring]
      exact dvd_sub h₁ (hpn.trans hC)
    rw [show t-c=x*(2*M*(t-c))+y*(N*(t-c)) by linear_combination -(t-c)*eq]
    exact dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpn _) _)
  refine ⟨v,?_,?_,?_⟩
  · unfold dcentre at e
    rw [Nat.cast_mul] at e
    rw [show M*v-(i+1+r-M)= -(2*a+2*i+M*C-d) by unfold v;linear_combination e]
    exact dvd_neg.mpr hC
  · intro hu
    have hv : Odd v := by
      obtain ⟨q,hq⟩ := hl
      obtain ⟨s,hs⟩ := hu
      exact ⟨q-x*k-s-1,by unfold v C;rw [hq,hs,Nat.cast_add];ring⟩
    rcases box_complex p N j l u v c hp ho hn hd hne hu hv hs with h|⟨hj,_,h⟩
    · exact Or.inl h
    have h₁ := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j+1)
    have h₂ := hp.odd_iff.mp ho
    have h₃ : 9 ≤ N := by rw [hn];nlinarith
    exact Or.inr ⟨by exact_mod_cast h₃,h⟩
  · intro hu
    have hv : Even v := by
      obtain ⟨q,hq⟩ := hl
      obtain ⟨s,hs⟩ := hu
      exact ⟨q-x*k-s-1,by unfold v C;rw [hq,hs,Nat.cast_add];ring⟩
    rcases box_complex p N j l v u c hp ho hn hd hne hv hu
        (fun t h => hs t (by rw [triple_swap];exact h)) with h|h
    · exact hpn.trans ((dvd_mul_left _ _).trans h)
    · exact h.2.1

end GaussVanishing
