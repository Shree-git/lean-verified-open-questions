import Lemmas.BPath

namespace GaussVanishing
noncomputable section

def routeLaw (m P R n p a d : ℤ) (H : ℕ) (F : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, IsCoprime (2*i+1) n → ∀ t X y Y X' y' Y' : ℤ,
    Face m P R d (a+i+H*t) X y Y →
    Face m P R d (a+i+H*(t+2*p)) X' y' Y' →
    F (a+i+H*t) + F X + (F y + F Y) = F (a+i+H*(t+2*p)) + F X' + (F y' + F Y')

theorem b_route (M n p r P R a d v : ℤ) (H N l : ℕ)
    (hm : 0 < M) (hn : 0 < n) (hp : 3 ≤ p) (hr : 3 ≤ r)
    (he : M=1 ∨ Even M) (ho : Odd n) (hc : IsCoprime M n)
    (hc₁ : IsCoprime (2*M) (n*(p*r))) (hc₂ : IsCoprime P (2*M*R)) (hc₃ : IsCoprime p (2*r))
    (hP : P ∣ H*p) (hR : R ∣ H*r) (hPR : P*R=n*(p*r))
    (hh : (H:ℤ)=M*n) (hN : (N:ℤ)=2*p*r) (heN : Even N)
    (hl : ¬(N:ℤ) ∣ l) (hv : ¬(N:ℤ) ∣ v) (hlr : 2*r ∣ (l:ℤ)) (hvp : 2*p ∣ v)
    (hd : dcentre a (H*l)-d=H*v)
    (law : routeLaw (2*M) P R n p a d H (centreC (H*N) a (H*l) d)) : False := by
  have hh' : 0 < H := by exact_mod_cast (show (0:ℤ) < H by rw [hh]; positivity)
  have hd' : 2*a+H*l-1-d=H*v := by simpa only [dcentre,Nat.cast_mul] using hd
  obtain ⟨i,j,hi,hi',hj,hj',hij,hij',hu,hz⟩ := b_index M n (p*r) hm hn (by nlinarith) he ho hc
  rw [← hh] at hi' hj'
  obtain ⟨C,hmi,hni⟩ := b_joint M n (p*r) H a d i j l v hh hc₁ hc hd' hij hij'
  obtain ⟨hz₁,hz₂⟩ := b_first_path M n (p*r) H a d i j l v hh
    ((dvd_mul_right _ _).trans hlr) ((dvd_mul_right _ _).trans hvp) hd' C hmi hni
  obtain ⟨hz₀,hz₃,hz₄⟩ := hz _ hz₁ hz₂
  rw [← mul_assoc,← hN] at hz₀ hz₃ hz₄
  obtain ⟨e,hep,her⟩ := b_slope p r hc₃
  obtain ⟨y,hy',hy⟩ := b_crt hc₂ (d-(a+i)) (a+i)
  obtain ⟨k,c,hk,hk',rfl⟩ := b_div_rep H hh' a y
  obtain ⟨u,hu₁,hu₂⟩ := b_crt hc k (-k-1)
  obtain ⟨w,b,hw,hw',eu⟩ := b_div_rep H hh' 0 u
  have hew : M ∣ w-k := by
    rw [show w-k=u-k-H*b by linarith]
    exact dvd_sub hu₁ (dvd_mul_of_dvd_left (hh ▸ dvd_mul_right _ _) _)
  have hew' : n ∣ k+w+1 := by
    rw [show k+w+1=u-(-k-1)-H*b by linarith]
    exact dvd_sub hu₂ (dvd_mul_of_dvd_left (hh ▸ dvd_mul_left _ _) _)
  obtain ⟨T,hmk,hnk⟩ := b_joint M n (p*r) H a d k w l v hh hc₁ hc hd' hew hew'
  rw [← hPR] at hni hnk
  have Hm : 2*M ∣ 2*H := mul_dvd_mul (dvd_refl _) (hh ▸ dvd_mul_right _ _)
  have Hp := hP.trans (mul_dvd_mul (dvd_refl _) hep)
  have Hr := hR.trans (mul_dvd_mul (dvd_refl _) ((dvd_mul_left r 2).trans her))
  have path := b_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm ((dvd_mul_right 2 r).trans her)
    Hp Hr hmi hni hmk hnk hy hy'
  refine slope_contra N l p r v (l-1-C-v) (l-1-T-v) c e hp hr hc₃ hN hep her ?_
    hl hv hlr hvp hz₀ hz₃ hz₄
  intro t
  have h := law i hu t _ _ _ _ _ _ (path t) (path (t+2*p))
  simp only [pair_progression H N l hh' heN a d v i j _ C hi hi' hj hj' hd,
    pair_progression H N l hh' heN a d v k w _ T hk hk' hw hw' hd] at h
  exact h

end
end GaussVanishing
