import Lemmas.HalfA

namespace GaussVanishing

theorem reflect_short (j H P : ℕ) (he : H = 2^j) (hd : 2 ∣ H) (u b a : ℤ) (L : ℕ)
    (hu : Int.gcd u ((H*2 : ℕ) : ℤ) = 1) (hb : Odd b)
    (θ : ℂ) (ht : IsPrimitiveRoot θ P) (hp : 3 ≤ P)
    (hc : Nat.Coprime P (H*2)) (hz : twistedSum θ u b (H*2) a L = 0)
    (hl : 0 < L) (hl' : L ≤ P*H) : False := by
  have hh : 0 < H := he ▸ by positivity
  have ho := odd_of_gcd u _ hu (dvd_mul_left _ _)
  have hp' : 0 < P := by omega
  have hn := (ht.isUnit hp'.ne').ne_zero
  have hpo := Nat.coprime_two_right.mp (hc.of_dvd_right (dvd_mul_left _ _))
  have hph := ht.pow_of_coprime H (hc.of_dvd_right (dvd_mul_right _ _)).symm
  have hnorm (x : ℤ) : ‖phase θ u b (H*2) x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (phase_power θ P _ u b (by positivity) ht.pow_eq_one x)
      (by positivity)
  have pair (x y : ℤ) (hx : a ≤ x) (hx' : x < a+H) (hxl : x < a+L)
      (hy : a ≤ y) (hy' : y < a+H) (hxy : (H : ℤ) ∣ u*(x+y)+b) : (P : ℤ) ∣ x-y := by
    have e := half_split j H P he hd u b a L ho hb θ ht hp' hc hz x y hxy
    have hs := half_geo _ _ H P hh (half_shift H hh hd u b hb θ hn) a L hl'
    obtain ⟨l,h₁,h₂,e₁⟩ := hs x hx hx'
    obtain ⟨m,h₃,_,e₂⟩ := hs y hy hy'
    have hv := geo_cancel P hp' hpo _ hph _ _ (hnorm x) (hnorm y) l m (h₂ hxl) h₁ h₃
      (by rw [← e₁,← e₂,← mul_add,e,mul_zero])
    have ht' := ht.pow_of_coprime (H*2) hc.symm
    have heq := congrArg (fun t : ℂ => t^(H*2)) (eq_neg_of_add_eq_zero_left hv)
    change (phase θ u b (H*2) x)^(H*2) = (-phase θ u b (H*2) y)^(H*2) at heq
    rw [(show Even (H*2) by simp).neg_pow] at heq
    unfold phase at heq
    have commute (v : ℤ) : (θ^v)^(H*2) = (θ^(H*2))^v := by
      cases v with
      | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast,← pow_mul,mul_comm n,pow_mul]
      | negSucc n => rw [zpow_negSucc,zpow_negSucc,inv_pow,← pow_mul,mul_comm (n+1),pow_mul]
    rw [mul_pow,mul_pow,root_period _ (by positivity),root_period _ (by positivity),
      mul_one,mul_one,commute,commute] at heq
    rw [← ht'.zpow_eq_one_iff_dvd,zpow_sub₀ (pow_ne_zero _ hn),div_eq_one_iff_eq
      (zpow_ne_zero _ (pow_ne_zero _ hn))]
    exact heq
  have hL : 2 ≤ L := by
    by_contra! h
    rw [twisted_eq,interval_range,show L=1 by omega,Finset.sum_range_one,Nat.cast_zero,add_zero] at hz
    exact phase_nonzero θ _ u b (by positivity) hn a hz
  have hg := Int.gcd_eq_gcd_ab u H
  rw [gcd_restrict hu (dvd_mul_right H 2), Nat.cast_one] at hg
  let t := -u.gcdA H * b - a
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds H hh a t
  let y := firstAt H a t
  have hy : (H : ℤ) ∣ u*(a+y)+b := by
    obtain ⟨v,hv⟩ := h₃
    refine ⟨u*v+u.gcdB H*b,?_⟩
    unfold y
    unfold t at hv ⊢
    linear_combination u*hv + b*hg
  have hy' : a < y := by
    have h2 : (2 : ℤ) ∣ H := by exact_mod_cast hd
    by_contra! h
    rw [show y=a by exact le_antisymm h h₁,show u*(a+a) = 2*(u*a) by ring] at hy
    have := h2.trans hy
    obtain ⟨v,hv⟩ := hb
    omega
  have hh' : y < a+H := h₂
  have h₄ := pair a y le_rfl (by omega) (by omega) h₁ h₂ hy
  have h₅ := pair (a+1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [show a+1+(y-1)=a+y by ring]; exact hy)
  have h6 : (P : ℤ) ∣ 2 := by
    rw [show (2 : ℤ) = a+1-(y-1)-(a-y) by ring]
    exact dvd_sub h₅ h₄
  have := Nat.le_of_dvd (by decide : 0 < 2) (show P ∣ 2 by exact_mod_cast h6)
  omega

theorem reflect_A (j P : ℕ) (u b a : ℤ) (L : ℕ)
    (hu : Int.gcd u ((2^(j+2) : ℕ) : ℤ) = 1) (hb : Odd b)
    (θ : ℂ) (ht : IsPrimitiveRoot θ P) (hp : 3 ≤ P)
    (hc : Nat.Coprime P (2^(j+2))) (hz : twistedSum θ u b (2^(j+2)) a L = 0) :
    P * period (j+2) (2^(j+2)) b ∣ L := by
  let H := 2^(j+1)
  have eq : 2^(j+2) = H*2 := pow_succ _ _
  rw [eq] at hu hc hz ⊢
  have hper : period (j+2) (H*2) b = H*2 := by
    simp [period,Int.not_even_iff_odd.mpr hb,show j+2 ≠ 1 by omega]
  rw [hper]
  have full (x : ℤ) (n : ℕ) (hd : P*(H*2) ∣ n) : twistedSum θ u b (H*2) x n = 0 :=
    suffA (j+2) 1 _ odd_one (by rw [eq,mul_one]) u b hu θ P ht hp hc x n (by rwa [hper])
  have add (x : ℤ) (n m : ℕ) :
      twistedSum θ u b (H*2) x (n+m) =
      twistedSum θ u b (H*2) x n + twistedSum θ u b (H*2) (x+n) m := by
    simp only [twisted_eq,interval_add]
  let N := P*(H*2)
  have hn : 0 < N := by unfold N H; positivity
  have hlt := Nat.mod_lt L hn
  have hr : twistedSum θ u b (H*2) a (L%N) = 0 := by
    have e := add a (L%N) (N*(L/N))
    rwa [Nat.mod_add_div,hz,full _ _ (dvd_mul_right N _),add_zero,eq_comm] at e
  by_contra hd
  have hne : L%N ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
  have e : N = P*H*2 := by unfold N; ring
  have h2 : 2 ∣ H := dvd_pow_self _ (by omega : j+1 ≠ 0)
  by_cases h : L%N ≤ P*H
  · exact reflect_short (j+1) H P rfl h2 u b a _ hu hb θ ht hp hc hr (by omega) h
  have hc' := add a (L%N) (N-L%N)
  rw [Nat.add_sub_of_le hlt.le,full _ _ (dvd_refl N),hr,zero_add] at hc'
  exact reflect_short (j+1) H P rfl h2 u b _ _ hu hb θ ht hp hc hc'.symm (by omega) (by omega)

end GaussVanishing
