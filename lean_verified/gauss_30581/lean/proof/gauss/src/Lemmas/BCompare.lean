import Lemmas.BFourier

namespace GaussVanishing
noncomputable section

def changeC (F : ℤ → ℂ) (v t : ℤ) := F t - F (t+v)

theorem change_cyc {N : ℕ} {F : ℤ → ℂ} (h : Cyc N F) (v : ℤ) : Cyc N (changeC F v) := by
  intro x y e
  unfold changeC
  rw [h x y e,h (x+v) (y+v) (by simpa using e)]

def tripleC (N l : ℕ) (v z : ℤ) :=
  changeC (changeC (changeC (countC N 0 l) (N/2 : ℕ)) v) z

theorem triple_cyc (N l : ℕ) (v z : ℤ) : Cyc N (tripleC N l v z) :=
  change_cyc (change_cyc (change_cyc (count_cyc N 0 l) _) _) _

theorem change_norm (N : ℕ) (hn : 0 < N) (F : ℤ → ℂ) (hf : Cyc N F)
    (s c : ℤ) : ‖ft N (changeC F c) s‖ = ‖ft N F s‖ * chord N (s*c) := by
  unfold changeC
  rw [ft_delta N hn F hf,norm_mul,← chord_neg N (s*c)]
  rfl

theorem triple_norm (N l : ℕ) (v z s : ℤ) (hn : 0 < N) (hs : ¬(N : ℤ) ∣ s) :
    ‖ft N (tripleC N l v z) s‖ =
    chord N (s*l) * chord N (s*((N/2 : ℕ):ℤ)) * chord N (s*v) * ratio N z s := by
  have e := congrArg norm (count_ft N hn l s)
  rw [norm_mul] at e
  change ‖ft N (countC N 0 l) s‖ * chord N s = chord N (s*l) at e
  have h := count_cyc N 0 l
  unfold tripleC ratio
  rw [change_norm _ hn _ (change_cyc (change_cyc h _) _),
    change_norm _ hn _ (change_cyc h _),change_norm _ hn _ h,← e,mul_comm z s]
  field_simp [chord_ne hn hs]

theorem compare_ft (N l : ℕ) (v z y c e D : ℤ) (hn : 4 ≤ N)
    (he : (N : ℤ) ∣ e*e-1) (hD : ¬(N : ℤ) ∣ D) (heD : ¬(N : ℤ) ∣ e*D)
    (hi : ∀ t, tripleC N l v z t + tripleC N l v y (c+e*t) =
      tripleC N l v z (t+D) + tripleC N l v y (c+e*(t+D))) :
    ‖ft N (tripleC N l v z) 1‖ = ‖ft N (tripleC N l v y) e‖ ∧
    ‖ft N (tripleC N l v z) e‖ = ‖ft N (tripleC N l v y) 1‖ := by
  have hn' : 0 < N := by omega
  have h (s : ℤ) (hs : ¬(N : ℤ) ∣ s*D) :
      ‖ft N (tripleC N l v z) s‖ = ‖ft N (tripleC N l v y) (e*s)‖ := by
    have hc : Cyc N (fun t => tripleC N l v z t + tripleC N l v y (c+e*t)) := by
      intro a b hab
      dsimp only
      rw [triple_cyc N l v z a b hab,triple_cyc N l v y (c+e*a) (c+e*b) (by
        rw [add_sub_add_left_eq_sub,← mul_sub]; exact dvd_mul_of_dvd_right hab _)]
    have hv := ft_inv_zero N hn' _ hc s D hi hs
    rw [ft_add,ft_affine N hn' _ (triple_cyc N l v y) s e c he] at hv
    rw [eq_neg_of_add_eq_zero_left hv,norm_neg,norm_mul,
      Complex.norm_eq_one_of_pow_eq_one (root_period N hn' _) hn'.ne',mul_one]
  constructor
  · simpa using h 1 (by simpa using hD)
  · rw [h e heD,ft_congr _ hn' _ _ _ he]

theorem compare_impossible (N l : ℕ) (v z y c e D : ℤ) (hn : 4 ≤ N)
    (he : (N : ℤ) ∣ e*e-1) (hD : ¬(N : ℤ) ∣ D) (heD : ¬(N : ℤ) ∣ e*D)
    (hi : ∀ t, tripleC N l v z t + tripleC N l v y (c+e*t) =
      tripleC N l v z (t+D) + tripleC N l v y (c+e*(t+D)))
    (hl : ¬(N : ℤ) ∣ l) (hv : ¬(N : ℤ) ∣ v)
    (hel : (N : ℤ) ∣ e*l+l) (hev : (N : ℤ) ∣ e*v-v)
    (heh : (N : ℤ) ∣ e*((N/2 : ℕ):ℤ)-((N/2 : ℕ):ℤ))
    (hz : ¬(N : ℤ) ∣ z) (hz1 : ¬(N : ℤ) ∣ z-1) (hz2 : ¬(N : ℤ) ∣ z+1)
    (ht1 : ¬(N : ℤ) ∣ e-1) (ht2 : ¬(N : ℤ) ∣ e+1) : False := by
  have ht : Int.gcd e N = 1 := by
    obtain ⟨a,ha⟩ := he
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨e,-a,by linear_combination ha⟩
  have hp : 0 < N := by omega
  have h1 : ¬(N : ℤ) ∣ 1 := by exact_mod_cast (by simp; omega : ¬ N ∣ 1)
  have he' : ¬(N : ℤ) ∣ e := fun h => heD (dvd_mul_of_dvd_left h _)
  have hh : ¬(N : ℤ) ∣ ((N/2 : ℕ):ℤ) := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega : 0 < N/2) (by omega : N/2 < N)
  have h := compare_ft N l v z y c e D hn he hD heD hi
  have hch : chord N (e*l) = chord N l := by
    rw [← chord_neg N (l:ℤ)]
    exact chord_congr hp (by simpa using hel)
  simp only [triple_norm _ _ _ _ _ hp h1,triple_norm _ _ _ _ _ hp he',one_mul,hch,
    chord_congr hp hev,chord_congr hp heh,mul_right_inj' (mul_ne_zero
      (mul_ne_zero (chord_ne hp hl) (chord_ne hp hh)) (chord_ne hp hv))] at h
  have hlt := ratio_max N z e hn hz hz1 hz2 ht ht1 ht2
  rw [h.1,h.2] at hlt
  exact (ratio_le N y e hn ht he' ht1 ht2).not_gt hlt

end
end GaussVanishing
