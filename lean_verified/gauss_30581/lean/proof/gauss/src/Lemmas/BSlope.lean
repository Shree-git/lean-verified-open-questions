import Lemmas.BCompare

namespace GaussVanishing

theorem b_crt {m n : ℤ} (hc : IsCoprime m n) (a b : ℤ) :
    ∃ c : ℤ, m ∣ c-a ∧ n ∣ c-b := by
  obtain ⟨x,y,h⟩ := hc
  refine ⟨a+(b-a)*x*m,⟨(b-a)*x,by ring⟩,⟨(a-b)*y,?_⟩⟩
  linear_combination (b-a)*h

theorem b_slope (p r : ℤ) (hc : IsCoprime p (2*r)) :
    ∃ e : ℤ, p ∣ e+1 ∧ 2*r ∣ e-1 := by
  simpa using b_crt hc (-1) 1

theorem slope_contra (N l : ℕ) (p r v z y c e : ℤ) (hp : 3 ≤ p) (hr : 3 ≤ r)
    (hc : IsCoprime p (2*r)) (hn : (N : ℤ) = 2*p*r)
    (hep : p ∣ e+1) (her : 2*r ∣ e-1)
    (hi : ∀ t, tripleC N l v z t + tripleC N l v y (c+e*t) =
      tripleC N l v z (t+2*p) + tripleC N l v y (c+e*(t+2*p)))
    (hl : ¬(N : ℤ) ∣ l) (hv : ¬(N : ℤ) ∣ v)
    (hlr : 2*r ∣ (l : ℤ)) (hvp : 2*p ∣ v)
    (hz : ¬(N : ℤ) ∣ z) (hz1 : ¬(N : ℤ) ∣ z-1) (hz2 : ¬(N : ℤ) ∣ z+1) : False := by
  have hN : (N : ℤ) = p*(2*r) := by rw [hn]; ring
  have h4 : 4 ≤ N := by
    have : (4:ℤ) ≤ N := by nlinarith
    omega
  have hd : ¬(N : ℤ) ∣ 2*p := by
    intro h
    have := Int.le_of_dvd (by omega : 0 < 2*p) h
    nlinarith
  have he : (N : ℤ) ∣ e*e-1 := by
    rw [hN,show e*e-1 = (e+1)*(e-1) by ring]
    exact mul_dvd_mul hep her
  have heD : ¬(N : ℤ) ∣ e*(2*p) := by
    intro h
    apply hd
    simpa only [show e*(e*(2*p))-(e*e-1)*(2*p)=2*p by ring] using
      dvd_sub (dvd_mul_of_dvd_right h e) (dvd_mul_of_dvd_left he (2*p))
  apply compare_impossible N l v z y c e (2*p) h4 he hd heD hi hl hv _ _ _ hz hz1 hz2
  · intro h
    rw [hN] at h
    have := dvd_sub hep ((dvd_mul_right p (2*r)).trans h)
    rw [show e+1-(e-1)=2 by ring] at this
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) this
    omega
  · intro h
    rw [hn] at h
    have := dvd_sub ((dvd_mul_left r (2*p)).trans h) ((dvd_mul_left r 2).trans her)
    rw [show e+1-(e-1)=2 by ring] at this
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) this
    omega
  · rw [hN,show e*l+l=(e+1)*l by ring]
    exact mul_dvd_mul hep hlr
  · rw [hN,mul_comm p,show e*v-v=(e-1)*v by ring]
    exact mul_dvd_mul her ((dvd_mul_left p 2).trans hvp)
  · have eq : ((N/2 : ℕ):ℤ) = p*r := by rw [show 2*p*r=2*(p*r) by ring] at hn; omega
    rw [eq,hn,show e*(p*r)-p*r=(e-1)*p*r by ring]
    exact mul_dvd_mul (mul_dvd_mul ((dvd_mul_right 2 r).trans her) (dvd_refl _)) (dvd_refl _)

end GaussVanishing
