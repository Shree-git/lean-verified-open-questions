import Lemmas.BFace

namespace GaussVanishing

theorem b_div_rep (H : ℕ) (hh : 0 < H) (a x : ℤ) :
    ∃ i c : ℤ, 0 ≤ i ∧ i < H ∧ x = a+i+H*c := by
  refine ⟨(x-a)%H,(x-a)/H,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),?_⟩
  linarith [Int.emod_add_mul_ediv (x-a) H]

theorem b_joint (M n q H a d i j l v : ℤ) (hh : H=M*n)
    (hc : IsCoprime (2*M) (n*q)) (hc' : IsCoprime M n)
    (hd : 2*a+H*l-1-d=H*v) (hi : M ∣ j-i) (hj : n ∣ i+j+1) :
    ∃ C : ℤ, 2*M ∣ j-i+H*C ∧ n*q ∣ 2*a+i+j+H*C-d := by
  obtain ⟨X,h₁,h₂⟩ := b_crt hc (a+i) (d-(a+i))
  have hm := (dvd_mul_left M 2).trans h₁
  have hn := (dvd_mul_right n q).trans h₂
  have hm' : M ∣ X-(a+j) := by
    rw [show X-(a+j)=X-(a+i)-(j-i) by ring]
    exact dvd_sub hm hi
  have hn' : n ∣ X-(a+j) := by
    rw [show X-(a+j)=X-(d-(a+i))-(i+j+1)+H*(l-v) by linear_combination -hd]
    exact dvd_add (dvd_sub hn hj) (dvd_mul_of_dvd_left (hh ▸ dvd_mul_left _ _) _)
  have he := hc'.mul_dvd hm' hn'
  rw [← hh] at he
  obtain ⟨C,hC⟩ := he
  refine ⟨C,?_,?_⟩
  · rw [show j-i+H*C=X-(a+i) by linarith];exact h₁
  · rw [show 2*a+i+j+H*C-d=X-(d-(a+i)) by linarith];exact h₂

theorem b_first_path (M n q H a d i j l v : ℤ) (hh : H=M*n)
    (hl : 2 ∣ l) (hv : 2 ∣ v)
    (hd : 2*a+H*l-1-d=H*v) (C : ℤ)
    (hm : 2*M ∣ j-i+H*C) (hn : n*q ∣ 2*a+i+j+H*C-d) :
    2*M ∣ j-i-M*n*((l-1-C-v)+1) ∧ n*q ∣ M*n*((l-1-C-v)+1)-(i+j+1) := by
  constructor
  · rw [← hh,show j-i-H*(l-1-C-v+1)=j-i+H*C-(l-v)*H by ring]
    exact dvd_sub hm (mul_dvd_mul (dvd_sub hl hv) (hh ▸ dvd_mul_right _ _))
  · rw [← hh,show H*(l-1-C-v+1)-(i+j+1)= -(2*a+i+j+H*C-d) by linear_combination hd]
    exact dvd_neg.mpr hn

theorem b_path (m P R H a d i j k w C T c e : ℤ)
    (hm : m ∣ 2*H) (heo : 2 ∣ e-1) (hp : P ∣ H*(e+1)) (hr : R ∣ H*(e-1))
    (hmi : m ∣ j-i+H*C) (hni : P*R ∣ 2*a+i+j+H*C-d)
    (hmk : m ∣ w-k+H*T) (hnk : P*R ∣ 2*a+k+w+H*T-d)
    (hy : m*R ∣ a+k+H*c-(a+i)) (hy' : P ∣ a+k+H*c-(d-(a+i))) (t : ℤ) :
    Face m P R d (a+i+H*t) (a+j+H*(C-t)) (a+k+H*(c+e*t)) (a+w+H*(T-(c+e*t))) := by
  have h₁ (u v s z : ℤ) (h : m ∣ v-u+H*s) : m ∣ a+v+H*(s-z)-(a+u+H*z) := by
    rw [show a+v+H*(s-z)-(a+u+H*z)=v-u+H*s-2*H*z by ring]
    exact dvd_sub h (dvd_mul_of_dvd_left hm _)
  have h₂ (u v s z : ℤ) (h : P*R ∣ 2*a+u+v+H*s-d) :
      P*R ∣ a+v+H*(s-z)+(a+u+H*z)-d := by
    rw [show a+v+H*(s-z)+(a+u+H*z)-d=2*a+u+v+H*s-d by ring];exact h
  have h₃ := h₂ i j C t hni
  have h₄ := h₂ k w T (c+e*t) hnk
  refine ⟨h₁ _ _ _ _ hmi,?_,h₁ _ _ _ _ hmk,(dvd_mul_right _ _).trans h₃,
    (dvd_mul_left _ _).trans h₃,?_,?_,(dvd_mul_right _ _).trans h₄,(dvd_mul_left _ _).trans h₄⟩
  · rw [show a+k+H*(c+e*t)-(a+i+H*t)=a+k+H*c-(a+i)+H*(e-1)*t by ring]
    have hme : m ∣ H*(e-1) := by
      obtain ⟨v,hv⟩ := heo
      rw [hv,show H*(2*v)=2*H*v by ring];exact dvd_mul_of_dvd_left hm _
    exact dvd_add ((dvd_mul_right _ _).trans hy) (dvd_mul_of_dvd_left hme _)
  · rw [show a+k+H*(c+e*t)+(a+i+H*t)-d=a+k+H*c-(d-(a+i))+H*(e+1)*t by ring]
    exact dvd_add hy' (dvd_mul_of_dvd_left hp _)
  · rw [show a+k+H*(c+e*t)-(a+i+H*t)=a+k+H*c-(a+i)+H*(e-1)*t by ring]
    exact dvd_add ((dvd_mul_left _ _).trans hy) (dvd_mul_of_dvd_left hr _)

end GaussVanishing
