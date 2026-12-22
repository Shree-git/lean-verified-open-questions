import Lemmas.BOneReflect
import Lemmas.TranslateA

namespace GaussVanishing

theorem oneB (s n W : ℕ) (hn : Odd n) (hW : W = 2^s*n)
    (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨
           (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hd : Odd d) (hdW : (W:ℤ) ∣ u*d+b-((W/2:ℕ):ℤ))
    (p e : ℕ) (hp : p.Prime) (hop : Odd p) (he : 1 ≤ e) (hnp : n = p^e)
    (A : ℤ) (L : ℕ) (_hz : twistedSum 1 u b W A L = 0)
    (hL : ((W/p:ℕ):ℤ) ∣ L)
    (hFib : ∀ x : ℤ, fibre (interval A L) (quad u b) (phase 1 u b (2^s)) (p^e) x = 0) :
    (W:ℤ) ∣ L ∨ (W:ℤ) ∣ dcentre A L - d := by
  have hs : 1 ≤ s := by rcases hyp with h|h <;> omega
  have hm : 2 ∣ 2^s := dvd_pow_self 2 (Nat.ne_of_gt hs)
  have h2 : 2 ∣ W := hW ▸ dvd_mul_of_dvd_left hm _
  have hu : Int.gcd u n = 1 := hyp.elim (fun h =>
    gcd_restrict h.2.1 (hW ▸ dvd_mul_left _ _)) (fun h => h.2.1)
  have hyp' : (2 ≤ s ∧ Odd u ∧ Odd b) ∨ (s = 1 ∧ Even u ∧ Odd b) :=
    hyp.imp (fun h => ⟨h.1,odd_of_gcd u W h.2.1 h2,h.2.2⟩) (fun h => ⟨h.1,h.2.2⟩)
  have hpn : p ∣ n := hnp ▸ dvd_pow_self p (Nat.ne_of_gt he)
  have hup := unit_not_dvd hu hp hpn
  have eq : W/2=2^s/2*n := by rw [hW,Nat.mul_div_right_comm hm]
  have hw : (n:ℤ) ∣ W := by exact_mod_cast (hW ▸ dvd_mul_left _ _ : n ∣ W)
  have hdn : (n:ℤ) ∣ u*d+b := by
    have h := hw.trans hdW
    rw [eq,Nat.cast_mul] at h
    simpa using dvd_add h (dvd_mul_left (n:ℤ) ((2^s/2:ℕ):ℤ))
  have hdm : ((2^s:ℕ):ℤ) ∣ u*d+b-((2^s/2:ℕ):ℤ) := by
    have h := (show ((2^s:ℕ):ℤ) ∣ W by exact_mod_cast
      (hW ▸ dvd_mul_right _ _ : 2^s ∣ W)).trans hdW
    rw [eq,Nat.cast_mul] at h
    obtain ⟨k,hk⟩ := hn
    have hk' : (n:ℤ) = 2*k+1 := by exact_mod_cast hk
    have hm' : ((2^s:ℕ):ℤ)=2*((2^s/2:ℕ):ℤ) := by omega
    obtain ⟨v,hv⟩ := h
    refine ⟨v+k,?_⟩
    linear_combination hv + ((2^s/2:ℕ):ℤ)*hk' - (k:ℤ)*hm'
  have cp := (Nat.coprime_two_left.mpr hn).pow_left s
  let M := 2^(s-1)
  have hm' : 2^s = 2*M := by unfold M;rw [←pow_succ',Nat.sub_add_cancel hs]
  have hmpos : 0 < M := by unfold M;positivity
  have hw' : W = M*(2*n) := by rw [hW,hm'];ring
  have hL' : W/p ∣ L := by exact_mod_cast hL
  rw [hW,Nat.mul_div_assoc _ hpn,hm',mul_comm 2 M,mul_assoc] at hL'
  obtain ⟨k,hk⟩ := hL'
  let l := 2*(n/p)*k
  have el : L=M*l := by rw [hk,mul_assoc]
  have ev : 2 ∣ l := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dl : n/p ∣ l := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  by_cases hnl : n ∣ l
  · left
    rw [hw',el]
    exact_mod_cast mul_dvd_mul_left M ((Nat.coprime_two_left.mpr hn).mul_dvd_of_dvd_of_dvd ev hnl)
  right
  obtain ⟨j,ej⟩ : ∃ j, e=j+1 := ⟨e-1,by omega⟩
  have law : oneLaw M n p j l A d := by
    intro x y hy hy' hx
    rw [hw'.symm,← el,hW,hnp]
    have hy₂ : ((2^s:ℕ):ℤ) ∣ y-x := by rw [hm',Nat.cast_mul,Nat.cast_ofNat];exact hy
    rw [hnp] at cp hdn hy'
    have ht := odd_centres (interval A L) (2^s) p e hp he hop (even_iff_two_dvd.mpr hm)
      cp u b d x y hup hdn (hx.imp_left (by omega)) hy₂ hy'
    have fb := b_count s u b d hyp' hd hdm (oddSet (interval A L) (p^e) u b x) ∅
      (by simpa [oddSet,fibre,phase] using hFib (quad u b x)) x
    rw [fb] at ht
    rw [show centreSet ∅ (2^s) d x = 0 by simp [centreSet,signedSet,countSet],mul_zero] at ht
    exact ht.symm
  have ci : IsCoprime (2*(M:ℤ)) n := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,← hm',Int.isCoprime_iff_nat_coprime]
    simpa using cp
  have rule := one_rule M n p j l A d hmpos hp hop (by rw [hnp,ej]) (even_iff_two_dvd.mpr ev) dl hnl ci law
  have ep : 3 ≤ (p:ℤ) := by have := hp.two_le;have := hp.odd_iff.mp hop;omega
  have em : (M:ℤ)=1 ∨ Even (M:ℤ) := by
    by_cases h : s=1
    · left;simp [M,h]
    right
    apply even_iff_two_dvd.mpr
    exact_mod_cast dvd_pow_self 2 (by omega : s-1 ≠ 0)
  have ed : Even (dcentre A (M*l)-d) := by
    have h : 2 ∣ M*l := dvd_mul_of_dvd_right ev _
    obtain ⟨r,hr⟩ := hd
    unfold dcentre
    rw [even_iff_two_dvd]
    omega
  rw [hw',el,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact run_finish n p M _ ep (by exact_mod_cast hpn) (by omega) em ed rule

end GaussVanishing
