import Lemmas.BCount

namespace GaussVanishing
open Finset
noncomputable section

def oddSet (S : Finset ℤ) (P : ℕ) (u b x : ℤ) :=
  S.filter fun k => (P:ℤ) ∣ quad u b k - quad u b x
def oddMult (P : ℕ) (d x : ℤ) : ℂ := if (P:ℤ) ∣ 2*x-d then 2 else 1

theorem oddSet_eq (S : Finset ℤ) (P : ℕ) (u b x y : ℤ) (h : (P:ℤ) ∣ y-x) :
    oddSet S P u b y = oddSet S P u b x := by
  apply filter_congr
  intro k _
  rw [show quad u b k-quad u b x = quad u b k-quad u b y+(quad u b y-quad u b x) by ring,
    dvd_add_left (quad_dvd _ _ _ _ _ h)]

theorem oddMult_one (p e : ℕ) (he : 1 ≤ e) (d x : ℤ) (hx : ¬(p:ℤ) ∣ 2*x-d) :
    oddMult (p^e) d x = 1 := by
  exact ite_eq_right (fun h => hx ((show (p:ℤ) ∣ ((p^e:ℕ):ℤ) by
    exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)).trans h))

theorem odd_indicator (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (u b d x k : ℤ)
    (hu : ¬(p:ℤ) ∣ u) (hd : ((p^e:ℕ):ℤ) ∣ u*d+b) (hx : e=1 ∨ ¬(p:ℤ) ∣ 2*x-d) :
    oddMult (p^e) d x * (if ((p^e:ℕ):ℤ) ∣ quad u b k-quad u b x then 1 else 0) =
    (if ((p^e:ℕ):ℤ) ∣ k-x then (1:ℂ) else 0)+(if ((p^e:ℕ):ℤ) ∣ k+x-d then 1 else 0) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have eq : ((p^e:ℕ):ℤ) ∣ quad u b k-quad u b x ↔
      ((p^e:ℕ):ℤ) ∣ k-x ∨ ((p^e:ℕ):ℤ) ∣ k+x-d := by
    rw [quad_diff,show (k-x)*(u*(k+x)+b)=u*((k-x)*(k+x-d))+(k-x)*(u*d+b) by ring,
      dvd_add_left (dvd_mul_of_dvd_right hd _),Nat.cast_pow]
    constructor
    · intro h
      have h' := pr.pow_dvd_of_dvd_mul_left _ hu h
      rcases hx with rfl|hx
      · simp only [pow_one] at h' ⊢
        exact pr.dvd_or_dvd h'
      by_cases hk : (p:ℤ) ∣ k-x
      · left
        apply pr.pow_dvd_of_dvd_mul_right _ _ h'
        intro hv
        apply hx
        rw [show 2*x-d = k+x-d-(k-x) by ring]
        exact dvd_sub hv hk
      · exact Or.inr (pr.pow_dvd_of_dvd_mul_left _ hk h')
    · rintro (h|h)
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  unfold oddMult
  simp only [eq]
  by_cases h : ((p^e:ℕ):ℤ) ∣ 2*x-d
  · have hh : ((p^e:ℕ):ℤ) ∣ k+x-d ↔ ((p^e:ℕ):ℤ) ∣ k-x := by
      rw [show k+x-d=k-x+(2*x-d) by ring,dvd_add_left h]
    simp only [hh,ite_eq_left h,or_self]
    rw [two_mul]
  · have h' (h₁ : ((p^e:ℕ):ℤ) ∣ k-x) : ¬((p^e:ℕ):ℤ) ∣ k+x-d := by
      intro h₂
      apply h
      rw [show 2*x-d=k+x-d-(k-x) by ring];exact dvd_sub h₂ h₁
    by_cases h₁ : ((p^e:ℕ):ℤ) ∣ k-x
    · simp only [h,h₁,h' h₁,true_or,ite_true,ite_false,one_mul,add_zero]
    · simp only [h,h₁,false_or,ite_false,one_mul,zero_add]

theorem odd_centres (S : Finset ℤ) (m p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (ho : Odd p)
    (hm : Even m) (hc : Nat.Coprime m (p^e)) (u b d x y : ℤ) (hu : ¬(p:ℤ) ∣ u)
    (hd : ((p^e:ℕ):ℤ) ∣ u*d+b) (hx : e=1 ∨ ¬(p:ℤ) ∣ 2*x-d)
    (hy : (m:ℤ) ∣ y-x) (hy' : ((p^e:ℕ):ℤ) ∣ y+x-d) :
    oddMult (p^e) d x * centreSet (oddSet S (p^e) u b x) m d x =
      centreSet S (m*p^e) d x + centreSet S (m*p^e) d y := by
  let P := p^e
  have hc' : IsCoprime (m:ℤ) (P:ℤ) := by rw [Int.isCoprime_iff_nat_coprime];simpa
  have join (k a X : ℤ) (h : (m:ℤ) ∣ X-a) :
      ((m*P:ℕ):ℤ) ∣ k-X ↔ (m:ℤ) ∣ k-a ∧ (P:ℤ) ∣ k-X := by
    rw [Nat.cast_mul,show k-a=k-X+(X-a) by ring,dvd_add_left h]
    exact ⟨fun t => ⟨(dvd_mul_right _ _).trans t,(dvd_mul_left _ _).trans t⟩,
      fun t => hc'.mul_dvd t.1 t.2⟩
  have count (a X Y : ℤ) (h₁ : (m:ℤ) ∣ X-a) (h₂ : (m:ℤ) ∣ Y-a)
      (h₃ : (P:ℤ) ∣ X-x) (h₄ : (P:ℤ) ∣ Y+x-d) :
      oddMult P d x * countSet (oddSet S P u b x) m a =
        countSet S (m*P) X + countSet S (m*P) Y := by
    unfold countSet oddSet
    rw [sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hx' : (P:ℤ) ∣ k-X ↔ (P:ℤ) ∣ k-x := by
      rw [show k-x=k-X+(X-x) by ring,dvd_add_left h₃]
    have hy'' : (P:ℤ) ∣ k-Y ↔ (P:ℤ) ∣ k+x-d := by
      rw [show k+x-d=k-Y+(Y+x-d) by ring,dvd_add_left h₄]
    simp only [join k a X h₁,join k a Y h₂,hx',hy'']
    by_cases h : (m:ℤ) ∣ k-a
    · simpa only [h,true_and,ite_true,P] using odd_indicator p e hp he u b d x k hu hd hx
    · simp [h]
  let M := ((m/2:ℕ):ℤ)
  let D := ((m*P/2:ℕ):ℤ)
  have eq : D=M*P := by unfold D M;rw [Nat.mul_div_right_comm hm.two_dvd,Nat.cast_mul]
  have hD : (P:ℤ) ∣ D := ⟨M,by rw [eq,mul_comm]⟩
  have hM : (m:ℤ) ∣ D-M := by
    obtain ⟨r,hr⟩ := (show Odd (P:ℤ) by exact_mod_cast (show Odd P from ho.pow))
    refine ⟨r,?_⟩
    have em : (m:ℤ) = 2*M := by unfold M;have := hm.two_dvd;omega
    rw [eq,hr,em];ring
  have signed (a X Y : ℤ) (h₁ : (m:ℤ) ∣ X-a) (h₂ : (m:ℤ) ∣ Y-a)
      (h₃ : (P:ℤ) ∣ X-x) (h₄ : (P:ℤ) ∣ Y+x-d) :
      oddMult P d x * signedSet (oddSet S P u b x) m a =
        signedSet S (m*P) X + signedSet S (m*P) Y := by
    have h := count (a+M) (X+D) (Y+D)
      (by rw [add_sub_add_comm]; exact dvd_add h₁ hM)
      (by rw [add_sub_add_comm]; exact dvd_add h₂ hM)
      (by rw [show X+D-x=X-x+D by ring]; exact dvd_add h₃ hD)
      (by rw [show Y+D+x-d=Y+x-d+D by ring]; exact dvd_add h₄ hD)
    unfold signedSet
    rw [mul_sub,count a X Y h₁ h₂ h₃ h₄,h]
    ring
  have h := signed (d-x) (d-y) (d-x) (by simpa using dvd_neg.mpr hy)
    (by simp) (by rw [show d-y-x= -(y+x-d) by ring];exact dvd_neg.mpr hy') (by simp)
  unfold centreSet
  rw [mul_sub,signed x x y (by simp) hy (by simp) hy',h]
  ring

end
end GaussVanishing
