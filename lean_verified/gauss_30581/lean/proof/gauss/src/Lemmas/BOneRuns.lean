import Lemmas.BBox

namespace GaussVanishing

def RunRule (N p M δ : ℤ) : Prop :=
  ∀ i u r : ℤ, 0 ≤ i → i < M → 0 ≤ r → r < M → δ+i=M*u+r →
    ∃ v : ℤ, N ∣ M*v-(i+1+r-M) ∧
      (Even u → 2*N ∣ u ∨ (9 ≤ N ∧ (2*N ∣ v-1 ∨ 2*N ∣ v+1))) ∧
      (Odd u → p ∣ v)

theorem run_even (N p M δ : ℤ) (hp : 3 ≤ p) (hd : p ∣ N)
    (h : RunRule N p M δ) (i u r : ℤ) (hi : 0 ≤ i) (hi' : i+1 < M)
    (hr : 0 ≤ r) (hr' : r+1 < M) (e : δ+i=M*u+r) : Even u := by
  apply Int.not_odd_iff_even.mp
  intro ho
  obtain ⟨x,hx,_,hx'⟩ := h i u r hi (by omega) hr (by omega) e
  obtain ⟨y,hy,_,hy'⟩ := h (i+1) u (r+1) (by omega) hi' (by omega) hr' (by omega)
  have h2 : p ∣ 2 := by
    rw [show (2:ℤ)=M*(y-x)-((M*y-(i+1+1+(r+1)-M))-(M*x-(i+1+r-M))) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub (hy' ho) (hx' ho)) _)
      (hd.trans (dvd_sub hy hx))
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) h2
  omega

theorem run_finish (N p M δ : ℤ) (hp : 3 ≤ p) (hd : p ∣ N)
    (hm : 0 < M) (he : M=1 ∨ Even M) (hδ : Even δ) (h : RunRule N p M δ) :
    M*(2*N) ∣ δ := by
  have ht : ∃ u, Even u ∧ δ=M*u := by
    rcases he with rfl|he
    · exact ⟨δ,hδ,(one_mul _).symm⟩
    let u := δ/M
    let r := δ%M
    have er : δ=M*u+r := by unfold u r;linarith [Int.emod_add_mul_ediv δ M]
    have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
    have hr' : r < M := Int.emod_lt_of_pos _ hm
    have hre : Even r := by rw [show r=δ-M*u by omega];exact hδ.sub (he.mul_right u)
    obtain ⟨k,hk⟩ := he
    obtain ⟨j,hj⟩ := hre
    have hu := run_even N p M δ hp hd h 0 u r le_rfl (by omega) hr (by omega) (by omega)
    refine ⟨u,hu,?_⟩
    by_contra hn
    have hu' := run_even N p M δ hp hd h (M-2) (u+1) (r-2) (by omega) (by omega)
      (by omega) (by omega) (by rw [mul_add,mul_one];omega)
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hu'
    omega
  obtain ⟨u,hu,eu⟩ := ht
  rw [eu]
  apply mul_dvd_mul (dvd_refl _)
  by_contra hne
  have aux (i : ℤ) (hi : 0 ≤ i) (hi' : i < M) :
      9 ≤ N ∧ (N ∣ 2*i+1 ∨ N ∣ 2*i+1-2*M) := by
    obtain ⟨v,hv,he',_⟩ := h i u i hi hi' hi hi' (by rw [eu])
    obtain ⟨hn,hv'⟩ := (he' hu).resolve_left hne
    refine ⟨hn,?_⟩
    rcases hv' with h'|h'
    · right
      rw [show 2*i+1-2*M=M*(v-1)-(M*v-(i+1+i-M)) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ((dvd_mul_left N 2).trans h') _) hv
    · left
      rw [show 2*i+1=M*(v+1)-(M*v-(i+1+i-M)) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right ((dvd_mul_left N 2).trans h') _) hv
  obtain ⟨hn,h0⟩ := aux 0 le_rfl hm
  have small (x : ℤ) (hx : 0 < x) (hx' : x < N) : ¬N ∣ x :=
    fun e => (Int.le_of_dvd hx e).not_gt hx'
  have h0' : N ∣ 1-2*M := by simpa using h0.resolve_left (small _ (by omega) (by omega))
  by_cases hm' : M=1
  · rw [hm'] at h0'
    exact small _ (by show 0 < -(1-2*1);omega) (by omega) (dvd_neg.mpr h0')
  have h1 := (aux 1 (by omega) (by omega)).2.resolve_left (small _ (by omega) (by omega))
  exact small _ (by show 0 < 2*1+1-2*M-(1-2*M);omega) (by omega) (dvd_sub h1 h0')

end GaussVanishing
