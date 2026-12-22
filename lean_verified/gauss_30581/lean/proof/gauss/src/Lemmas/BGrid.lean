import Lemmas.BIndex

namespace GaussVanishing
open Finset
noncomputable section

theorem count_progression (H N l : ℕ) (hh : 0 < H) (a i t : ℤ) (hi : 0 ≤ i) (hi' : i < H) :
    countC (H*N) a (H*l) (a+i+H*t) = countC N 0 l t := by
  unfold countC
  simp only [← sum_filter]
  symm
  have hh' : 0 < (H : ℤ) := by omega
  have ht (x : ℤ) : ((H*N:ℕ):ℤ) ∣ a+i+H*x-(a+i+H*t) ↔ (N : ℤ) ∣ x-t := by
    rw [Nat.cast_mul,add_sub_add_left_eq_sub,← mul_sub,mul_dvd_mul_iff_left hh'.ne']
  have hm (x : ℤ) : a+i+H*x ∈ interval a (H*l) ↔ x ∈ interval 0 l := by
    simp only [mem_interval,Nat.cast_mul,zero_add]
    constructor
    · rintro ⟨h,h'⟩
      constructor
      · by_contra! hn
        have : x ≤ -1 := by omega
        nlinarith
      · by_contra! hn; nlinarith
    · rintro ⟨h,h'⟩
      have : x+1 ≤ l := by omega
      constructor <;> nlinarith
  apply sum_bij' (fun x _ => a+i+H*x) (fun y _ => (y-(a+i))/H)
  · intro x hx
    simpa only [mem_filter,hm,ht] using hx
  · intro y hy
    have hd := (dvd_mul_right (H : ℤ) N).trans (by simpa using (mem_filter.mp hy).2 :
      (H : ℤ)*N ∣ y-(a+i+H*t))
    have h : (H : ℤ) ∣ y-(a+i) := by
      rw [show y-(a+i)=y-(a+i+H*t)+H*t by ring]; exact dvd_add hd (dvd_mul_right _ _)
    rw [mem_filter,← hm,← ht,Int.mul_ediv_cancel' h,add_sub_cancel]
    exact mem_filter.mp hy
  · intro x _
    rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ hh'.ne']
  · intro y hy
    obtain ⟨w,hw⟩ := (mem_filter.mp hy).2
    rw [Nat.cast_mul] at hw
    rw [show y-(a+i)=(H:ℤ)*(t+N*w) by linear_combination hw,
      Int.mul_ediv_cancel_left _ hh'.ne']
    linear_combination -hw
  · intros; rfl

def signedC (W : ℕ) (A : ℤ) (L : ℕ) := changeC (countC W A L) (W/2 : ℕ)
def centreC (W : ℕ) (A : ℤ) (L : ℕ) (d x : ℤ) :=
  signedC W A L x - signedC W A L (d-x)

theorem signed_reflect (W : ℕ) (hw : Even W) (A : ℤ) (L : ℕ) (x : ℤ) :
    signedC W A L (dcentre A L-x) = signedC W A L x := by
  unfold signedC changeC
  rw [count_reflect,← count_reflect W A L (x+((W/2:ℕ):ℤ))]
  congr 1
  apply count_cyc
  obtain ⟨k,hk⟩ := hw
  exact ⟨1,by omega⟩

theorem centre_progression (H N l : ℕ) (hh : 0 < H) (hn : Even N)
    (a d v i t : ℤ) (hi : 0 ≤ i) (hi' : i < H)
    (hd : dcentre a (H*l)-d=H*v) :
    centreC (H*N) a (H*l) d (a+i+H*t) =
    changeC (signedC N 0 l) v t := by
  have e (x : ℤ) : signedC (H*N) a (H*l) (a+i+H*x) = signedC N 0 l x := by
    unfold signedC changeC
    rw [count_progression H N l hh _ _ _ hi hi',Nat.mul_div_assoc H hn.two_dvd,
      Nat.cast_mul,add_assoc,← mul_add,count_progression H N l hh _ _ _ hi hi']
  unfold centreC
  rw [show d-(a+i+H*t)=dcentre a (H*l)-(a+i+H*(t+v)) by linear_combination -hd,
    signed_reflect _ (hn.mul_left H),e,e]
  rfl

theorem pair_progression (H N l : ℕ) (hh : 0 < H) (hn : Even N)
    (a d v i j t C : ℤ) (hi : 0 ≤ i) (hi' : i < H) (hj : 0 ≤ j) (hj' : j < H)
    (hd : dcentre a (H*l)-d=H*v) :
    centreC (H*N) a (H*l) d (a+i+H*t) + centreC (H*N) a (H*l) d (a+j+H*(C-t)) =
      tripleC N l v (l-1-C-v) t := by
  rw [centre_progression H N l hh hn _ _ _ _ _ hi hi' hd,
    centre_progression H N l hh hn _ _ _ _ _ hj hj' hd]
  change _ + _ = changeC (changeC (signedC N 0 l) v) (l-1-C-v) t
  unfold changeC
  rw [← signed_reflect N hn 0 l (C-t),← signed_reflect N hn 0 l (C-t+v),
    show dcentre 0 l-(C-t)=t+((l:ℤ)-1-C-v)+v by unfold dcentre;ring,
    show dcentre 0 l-(C-t+v)=t+((l:ℤ)-1-C-v) by unfold dcentre;ring]
  ring

end
end GaussVanishing
