import Lemmas.BLaw
import Lemmas.TranslateA

namespace GaussVanishing

theorem twoB (s n W : ℕ) (hn : Odd n) (hW : W = 2^s*n)
    (u b : ℤ)
    (hyp : (2 ≤ s ∧ Int.gcd u W = 1 ∧ Odd b) ∨
           (s = 1 ∧ Int.gcd u n = 1 ∧ Even u ∧ Odd b))
    (d : ℤ) (hd : Odd d) (hdW : (W:ℤ) ∣ u*d+b-((W/2:ℕ):ℤ))
    (p r e f : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hop : Odd p) (hor : Odd r) (he : 1 ≤ e) (hf : 1 ≤ f) (hnpr : n = p^e*r^f)
    (A : ℤ) (L : ℕ) (_hz : twistedSum 1 u b W A L = 0)
    (hL : ((W/p:ℕ):ℤ) ∣ L) (hδ : ((W/r:ℕ):ℤ) ∣ dcentre A L - d)
    (hFib : ∀ x : ℤ, fibre (interval A L) (quad u b) (phase 1 u b (2^s*r^f)) (p^e) x = 0) :
    (W:ℤ) ∣ L ∨ (W:ℤ) ∣ dcentre A L - d := by
  have hs : 1 ≤ s := by rcases hyp with h|h <;> omega
  have hm : 2 ∣ 2^s := dvd_pow_self 2 (Nat.ne_of_gt hs)
  have h2 : 2 ∣ W := hW ▸ dvd_mul_of_dvd_left hm _
  have hu : Int.gcd u n = 1 := hyp.elim (fun h =>
    gcd_restrict h.2.1 (hW ▸ dvd_mul_left _ _)) (fun h => h.2.1)
  have hyp' : (2 ≤ s ∧ Odd u ∧ Odd b) ∨ (s = 1 ∧ Even u ∧ Odd b) :=
    hyp.imp (fun h => ⟨h.1,odd_of_gcd u W h.2.1 h2,h.2.2⟩) (fun h => ⟨h.1,h.2.2⟩)
  have hpn : p^e ∣ n := hnpr ▸ dvd_mul_right _ _
  have hrn : r^f ∣ n := hnpr ▸ dvd_mul_left _ _
  have hup := unit_not_dvd hu hp ((dvd_pow_self p (Nat.ne_of_gt he)).trans hpn)
  have hur := unit_not_dvd hu hr ((dvd_pow_self r (Nat.ne_of_gt hf)).trans hrn)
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
  have cp : Nat.Coprime (2^s*r^f) (p^e) :=
    ((Nat.coprime_two_left.mpr hop).pow_left s |>.mul_left
      ((hp.coprime_iff_not_dvd.mpr (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))).symm.pow_left f)).pow_right e
  have cr := ((Nat.coprime_two_left.mpr hor).pow_left s).pow_right f
  let B : BData := ⟨s,p,r,e,f,u,b,d,interval A L,hp,hr,he,hf,hop,hor,
    even_iff_two_dvd.mpr hm,cp,cr,hyp',hup,hur,hd,hdm,
    (Int.natCast_dvd_natCast.mpr hpn).trans hdn,(Int.natCast_dvd_natCast.mpr hrn).trans hdn,hFib⟩
  have ew : W = B.W := by
    change W=2^s*r^f*p^e
    rw [hW,hnpr];ring
  rw [ew] at hL hδ ⊢
  exact B.conclude hs A L rfl hL hδ

end GaussVanishing
