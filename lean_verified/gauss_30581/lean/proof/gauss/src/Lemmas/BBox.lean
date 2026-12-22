import Lemmas.BAdjacent

namespace GaussVanishing
open Finset

def box (N l : ℕ) (t : ℤ) : ℤ :=
  if t % (2*(N : ℤ)) < l then 1 else 0
def signedBox (N l : ℕ) (t : ℤ) := box N l t - box N l (t+N)
def diffBox (N l : ℕ) (a b t : ℤ) :=
  signedBox N l t - signedBox N l (t+a) - signedBox N l (t+b) + signedBox N l (t+a+b)

theorem box_complex (p N j l : ℕ) (a b c : ℤ) (hp : p.Prime) (ho : Odd p)
    (hn : N=p^(j+1)) (hd : N/p ∣ l) (hne : ¬N ∣ l)
    (hu : Even a) (hv : Odd b)
    (hs : ∀ t : ℤ, tripleC (2*N) l a b t ≠ 0 → j ≠ 0 ∧ (p : ℤ) ∣ t-c) :
    (2*(N : ℤ)) ∣ a ∨ (j ≠ 0 ∧ (p : ℤ) ∣ a ∧
      ((2*(N : ℤ)) ∣ b-1 ∨ (2*(N : ℤ)) ∣ b+1)) := by
  have hn' : 0 < N := hn ▸ pow_pos hp.pos _
  have hon : Odd N := hn ▸ ho.pow
  have hpn : p ∣ N := hn ▸ dvd_pow_self _ (by omega : j+1 ≠ 0)
  let R := root (2*N)
  have hR : R^N= -1 := by simpa only [R,zpow_natCast] using b_root_half' N hn'
  have lift (x : ℤ) : (R^x)^N = (-1:ℂ)^x := by
    rw [← hR]
    cases x with
    | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast,← pow_mul,mul_comm n,pow_mul]
    | negSucc n => rw [zpow_negSucc,zpow_negSucc,inv_pow,← pow_mul,mul_comm (n+1),pow_mul]
  have hA : (R^(-a))^N = 1 := by rw [lift,zpow_neg,hu.neg_one_zpow,inv_one]
  have hB : (R^(-b))^N = -1 := by rw [lift,zpow_neg,hv.neg_one_zpow];norm_num
  have hb : 1-R^(-b) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,one_pow] at hB;norm_num at hB
  by_cases ha : 1-R^(-a)=0
  · left
    have h := ((root_primitive (2*N) (by omega)).zpow_eq_one_iff_dvd _).mp (sub_eq_zero.mp ha).symm
    simpa using h
  have hj : j ≠ 0 := by
    intro e
    have hz : tripleC (2*N) l a b = fun _ => 0 := by
      funext t
      by_contra h
      exact (hs t h).1 e
    have h := box_ft N l a b 1 hn'
    simp only [hz,ft,zero_mul,sum_const_zero,one_mul] at h
    have hl : 1-R^(l:ℤ) ≠ 0 := fun h => hne ((dvd_mul_left N 2).trans
      (Int.natCast_dvd_natCast.mp (((root_primitive (2*N) (by omega)).zpow_eq_one_iff_dvd _).mp
        (sub_eq_zero.mp h).symm)))
    have hm : 1-R^(-(N:ℤ)) ≠ 0 := by rw [zpow_neg,zpow_natCast,hR];norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl hm) ha) hb h.symm
  have hpl : p ∣ l := by
    rw [hn,pow_succ,Nat.mul_div_cancel _ hp.pos] at hd
    exact (dvd_pow_self _ hj).trans hd
  obtain ⟨T,hT⟩ := box_char p N l a b c hp.pos hn' hpn hpl hne (fun t h => (hs t h).2)
  have h := box_mass p hp.pos a b c (R^(-a)) (R^(-b)) T R hT
  have h₂ : ¬(p:ℤ) ∣ 2 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
    (hp.odd_iff.mp ho)) (by exact_mod_cast h)
  have hpa := mass_res p N a b c _ _ _ _ hon h (by rw [hon.neg_pow,hR,neg_neg]) hA hB
    (fun _ h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_left h₂)
  refine Or.inr ⟨hj,hpa,?_⟩
  have hr : R ≠ 0 := b_root_ne _
  rcases mass_adj p a b c _ _ _ _ h (fun h => h₂ (dvd_trans h (one_dvd _))) hpa ha hb
    (zpow_ne_zero _ hr) hr with h|h
  · right
    have e := (root_eq (2*N) (by omega) (-a + (a-b)) 1).mp (by
      rw [show -a+(a-b)= -b by ring,zpow_one];exact h)
    rw [show -a+(a-b)-1= -(b+1) by ring,dvd_neg] at e
    simpa using e
  · left
    have e := ((root_primitive (2*N) (by omega)).zpow_eq_one_iff_dvd (1+ -b)).mp
      (by rw [zpow_add₀ hr,zpow_one];exact h)
    rw [show 1+ -b= -(b-1) by ring,dvd_neg] at e
    simpa using e

theorem box_count (N l : ℕ) (hl : l < 2*N) (t : ℤ) :
    countC (2*N) 0 l t = (box N l t : ℂ) := by
  have h (k : ℤ) (hk : k ∈ interval 0 l) : ((2*N:ℕ):ℤ) ∣ k-t ↔ k=t%(2*(N:ℤ)) := by
    rw [mem_interval] at hk
    rw [← Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_ofNat]
    unfold Int.ModEq
    rw [Int.emod_eq_of_lt hk.1 (by omega : k < 2*(N:ℤ)),eq_comm]
  unfold countC box
  rw [sum_congr rfl (fun k hk => if_congr (h k hk) rfl rfl)]
  simp only [sum_ite_eq',mem_interval,zero_add,Int.emod_nonneg t (by omega : 2*(N:ℤ) ≠ 0),true_and]
  split <;> simp

theorem signed_box (p N j l : ℕ) (a b c : ℤ) (hp : p.Prime) (ho : Odd p)
    (hn : N=p^(j+1)) (_hl : Even l) (hd : N/p ∣ l) (hne : ¬N ∣ l)
    (hu : Even a) (hv : Odd b)
    (hs : ∀ t : ℤ, diffBox N l a b t ≠ 0 → j ≠ 0 ∧ (p : ℤ) ∣ t-c)
    (hlt : l < 2*N) :
    (2*(N : ℤ)) ∣ a ∨ (j ≠ 0 ∧ (p : ℤ) ∣ a ∧
      ((2*(N : ℤ)) ∣ b-1 ∨ (2*(N : ℤ)) ∣ b+1)) := by
  apply box_complex p N j l a b c hp ho hn hd hne hu hv
  intro t ht
  apply hs
  intro e
  apply ht
  have h := congrArg (fun z : ℤ => (z:ℂ)) e
  unfold diffBox signedBox at h
  push_cast at h
  simp only [tripleC,changeC,Nat.mul_div_cancel_left _ (by decide : 0 < 2),box_count _ _ hlt]
  rw [show t+b+a=t+a+b by ring]
  linear_combination h

end GaussVanishing
