import Lemmas.BSlope

namespace GaussVanishing

theorem b_pick (M q : ℤ) (hm : 2 ≤ M) (hq : 9 ≤ q) :
    ∃ s : ℤ, (s=1 ∨ s=3 ∧ 8 ≤ M) ∧ ¬q ∣ s ∧ ¬q ∣ s-M ∧ ¬q ∣ s+M := by
  have small (t : ℤ) (ht : 0 < t) (ht' : t < q) : ¬q ∣ t :=
    fun h => (Int.le_of_dvd ht h).not_gt ht'
  by_cases h : q ∣ 1-M ∨ q ∣ 1+M
  · have h8 : 8 ≤ M := by
      rcases h with h|h
      · have := Int.le_of_dvd (show 0 < -(1-M) by omega) (dvd_neg.mpr h); omega
      · have := Int.le_of_dvd (show 0 < 1+M by omega) h; omega
    refine ⟨3,Or.inr ⟨rfl,h8⟩,small _ (by omega) (by omega),?_,?_⟩
    · intro hd
      rcases h with h|h
      · exact small _ (by show 0 < 3-M-(1-M);omega) (by omega) (dvd_sub hd h)
      · exact small _ (by show 0 < 3-M+(1+M);omega) (by omega) (dvd_add hd h)
    · intro hd
      rcases h with h|h
      · exact small _ (by show 0 < 3+M+(1-M);omega) (by omega) (dvd_add hd h)
      · exact small _ (by show 0 < 3+M-(1+M);omega) (by omega) (dvd_sub hd h)
  exact ⟨1,Or.inl rfl,small _ (by omega) (by omega),(not_or.mp h).1,(not_or.mp h).2⟩

theorem b_index (M n q : ℤ) (hm : 0 < M) (hn : 0 < n) (hq : 9 ≤ q)
    (he : M=1 ∨ Even M) (ho : Odd n) (hc : IsCoprime M n) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < M*n ∧ 0 ≤ j ∧ j < M*n ∧ M ∣ j-i ∧ n ∣ i+j+1 ∧
      IsCoprime (2*i+1) n ∧
      ∀ z : ℤ, 2*M ∣ j-i-M*n*(z+1) → n*q ∣ M*n*(z+1)-(i+j+1) →
      ¬2*q ∣ z ∧ ¬2*q ∣ z-1 ∧ ¬2*q ∣ z+1 := by
  rcases he with rfl|he
  · refine ⟨0,n-1,by omega,by omega,by omega,by omega,one_dvd _,by simp,⟨1,0,by ring⟩,?_⟩
    intro z h h'
    have hz : q ∣ z := by
      rw [show 1*n*(z+1)-(0+(n-1)+1)=n*z by ring] at h'
      exact (mul_dvd_mul_iff_left hn.ne').mp h'
    have hq' := dvd_mul_left q 2
    refine ⟨?_,?_,?_⟩
    · rintro ⟨v,hv⟩
      obtain ⟨r,hr⟩ := ho
      rw [hv,show n-1-0-1*n*(2*q*v+1)= -1-2*(n*q*v) by ring] at h
      omega
    · intro h1
      have := dvd_sub hz (hq'.trans h1)
      rw [show z-(z-1)=1 by ring] at this
      have := Int.le_of_dvd (by decide : (0:ℤ)<1) this; omega
    · intro h1
      have := dvd_sub (hq'.trans h1) hz
      rw [show z+1-z=1 by ring] at this
      have := Int.le_of_dvd (by decide : (0:ℤ)<1) this; omega
  obtain ⟨r,hr⟩ := he
  obtain ⟨k,hk⟩ := ho
  obtain ⟨s,hs,h₀,h₁,h₂⟩ := b_pick M q (by omega) hq
  let d := if n=1 then 0 else M
  let T := (M+s)*n-1
  have ht : 2 ∣ T-d := by
    have he : 2 ∣ (M+s)*n-1 := by
      rcases hs with rfl|⟨rfl,_⟩
      · exact ⟨r*n+k,by linear_combination n*hr + hk⟩
      · exact ⟨(r+1)*n+k,by linear_combination n*hr + hk⟩
    unfold T d; split <;> omega
  obtain ⟨j,hj⟩ := ht
  have hsize : d ≤ T ∧ T+d < 2*(M*n) := by
    unfold T d
    split
    · rename_i h; rw [h]; omega
    · have h3 : 3 ≤ n := by omega
      have hm' : 2 ≤ M := by omega
      rcases hs with rfl|⟨rfl,_⟩ <;> constructor <;> nlinarith
  have hd : 0 ≤ d := by unfold d; split <;> omega
  refine ⟨j+d,j,by omega,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · rw [show j-(j+d)= -d by ring,dvd_neg]
    unfold d; split <;> simp
  · exact ⟨M+s,by unfold T at hj; linarith⟩
  · have h : 2*(j+d)+1 = d+(M+s)*n := by unfold T at hj;linarith
    rw [h]
    unfold d; split
    · rename_i h; exact ⟨0,1,by rw [h];ring⟩
    · obtain ⟨a,b,e⟩ := hc
      exact ⟨a,b-a*(M+s),by linear_combination e⟩
  · intro z _ h
    rw [show M*n*(z+1)-(j+d+j+1)=n*(M*z-s) by unfold T at hj;linear_combination hj] at h
    have hv := (mul_dvd_mul_iff_left hn.ne').mp h
    have aux (a : ℤ) (ha : 2*q ∣ z-a) : q ∣ s-M*a := by
      rw [show s-M*a=M*(z-a)-(M*z-s) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ((dvd_mul_left q 2).trans ha) _) hv
    exact ⟨fun h => h₀ (by simpa using aux 0 (by simpa using h)),
      fun h => h₁ (by simpa using aux 1 h),fun h => h₂ (by simpa using aux (-1) (by simpa using h))⟩

end GaussVanishing
