import Lemmas.GeoA
import Lemmas.EdgesA

namespace GaussVanishing
open Finset

theorem half_zero (j H P : ℕ) (he : H = 2^j) (u b a : ℤ) (L : ℕ)
    (θ : ℂ) (ht : IsPrimitiveRoot θ P) (hp : 0 < P) (hc : Nat.Coprime P (H*2))
    (hz : twistedSum θ u b (H*2) a L = 0) (x : ℤ) :
    (∑ k ∈ interval a L with (H : ℤ) ∣ quad u b k-x, phase θ u b (H*2) k) = 0 := by
  have hh : 0 < H := he ▸ by positivity
  rw [twisted_eq] at hz
  have hn := ((root_primitive H hh).isUnit hh.ne').ne_zero
  have hv (i : ℕ) : ∑ k ∈ interval a L, phase θ u b (H*2) k *
      root H ^ ((i : ℤ)*(quad u b k-x)) = 0 := by
    have h : Nat.Coprime (1+i*2) (H*2) := by
      rw [he,← pow_succ]
      apply Nat.Coprime.pow_right
      rw [Nat.mul_comm i 2,Nat.coprime_add_mul_left_left]
      simp
    have e := freq_zero (interval a L) (quad u b) (fun k => θ^k) (H*2) P (1+i*2)
      (by positivity) hp hc.symm h (fun k _ => twist_power θ P ht.pow_eq_one k) hz
    rw [← zero_mul (root H ^ ((i : ℤ)*(-x))),← e,freq,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [sub_eq_add_neg,mul_add,zpow_add₀ hn,← mul_assoc,root_nat_mul,pow_add,pow_one,
      Nat.mul_comm i 2,pow_mul,scale_down H 2 (by decide),root_nat_mul]
    unfold phase
    ring
  have e := sum_eq_zero (s := range H) (fun i _ => hv i)
  rw [sum_comm] at e
  apply mul_left_cancel₀ (show (H : ℂ) ≠ 0 by exact_mod_cast hh.ne')
  rw [mul_zero,← e,sum_filter,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,orth H hh]
  split <;> simp [mul_comm]

theorem half_split (j H P : ℕ) (he : H = 2^j) (hd : 2 ∣ H) (u b a : ℤ) (L : ℕ)
    (hu : Odd u) (hb : Odd b) (θ : ℂ) (ht : IsPrimitiveRoot θ P) (hp : 0 < P)
    (hc : Nat.Coprime P (H*2)) (hz : twistedSum θ u b (H*2) a L = 0)
    (x y : ℤ) (hxy : (H : ℤ) ∣ u*(x+y)+b) :
    (∑ k ∈ interval a L with (H : ℤ) ∣ k-x, phase θ u b (H*2) k) +
    (∑ k ∈ interval a L with (H : ℤ) ∣ k-y, phase θ u b (H*2) k) = 0 := by
  have h2 : (2 : ℤ) ∣ H := by exact_mod_cast hd
  have pr : Prime (2 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  have sep (k : ℤ) (h : (2 : ℤ) ∣ k-x) : ¬(2 : ℤ) ∣ u*(k+x)+b := by
    intro hv
    apply Int.not_even_iff_odd.mpr hb
    rw [even_iff_two_dvd]
    have := dvd_mul_of_dvd_right (show (2 : ℤ) ∣ k+x by omega) u
    omega
  have eq (k : ℤ) : (H : ℤ) ∣ u*(k+x)+b ↔ (H : ℤ) ∣ k-y := by
    rw [show u*(k+x)+b = u*(k-y)+(u*(x+y)+b) by ring,dvd_add_left hxy,he,Nat.cast_pow,
      Nat.cast_ofNat]
    exact ⟨pr.pow_dvd_of_dvd_mul_left j (fun h => Int.not_even_iff_odd.mpr hu
      (even_iff_two_dvd.mpr h)), fun h => dvd_mul_of_dvd_right h _⟩
  rw [← sum_union]
  · refine Eq.trans ?_ (half_zero j H P he u b a L θ ht hp hc hz (quad u b x))
    apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_union,mem_filter,← and_or_left,quad_diff,← eq k]
    rw [he,Nat.cast_pow,Nat.cast_ofNat]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro (h|h)
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    · intro h
      by_cases hk : (2 : ℤ) ∣ k-x
      · exact Or.inl (pr.pow_dvd_of_dvd_mul_right j (sep k hk) h)
      · exact Or.inr (pr.pow_dvd_of_dvd_mul_left j hk h)
  · apply disjoint_left.mpr
    intro k hk hk'
    exact sep k (h2.trans (mem_filter.mp hk).2) (h2.trans ((eq k).mpr (mem_filter.mp hk').2))

theorem half_shift (H : ℕ) (hh : 0 < H) (hd : 2 ∣ H) (u b : ℤ) (hb : Odd b)
    (θ : ℂ) (ht : θ ≠ 0) (k : ℤ) :
    phase θ u b (H*2) (k+H) = -(θ^H)*phase θ u b (H*2) k := by
  have hn := ((root_primitive (H*2) (by positivity)).isUnit (by positivity)).ne_zero
  have h : root (H*2) ^ quad u b (k+H) = root (H*2) ^ (quad u b k+H) := by
    apply (root_eq _ (by positivity) _ _).mpr
    obtain ⟨v,hv⟩ := hb
    obtain ⟨r,hr⟩ := (show (2 : ℤ) ∣ H by exact_mod_cast hd)
    refine ⟨u*k+u*r+v,?_⟩
    push_cast
    unfold quad
    linear_combination (H : ℤ)*hv + (H : ℤ)*u*hr
  unfold phase
  rw [h,zpow_add₀ hn,zpow_natCast,zpow_add₀ ht,zpow_natCast,
    show root (H*2)^H = -1 by
      rw [mul_comm H 2]
      simpa only [zpow_one,(root_primitive 2 (by decide)).eq_neg_one_of_two_right]
        using scale_down 2 H hh 1]
  ring

theorem half_geo (f : ℤ → ℂ) (z : ℂ) (H P : ℕ) (hh : 0 < H)
    (hs : ∀ k, f (k+H) = z*f k) (a : ℤ) (L : ℕ) (hl : L ≤ P*H)
    (x : ℤ) (hx : a ≤ x) (hx' : x < a+H) :
    ∃ n : ℕ, n ≤ P ∧ (x < a+L → 0 < n) ∧
      (1-z)*(∑ k ∈ interval a L with (H : ℤ) ∣ k-x, f k) = f x*(1-z^n) := by
  obtain ⟨t,n,h₁,h₂,h₃,h₄,e⟩ := progression f a x L H hh
  have eq := small_dvd (dvd_mul_right (H : ℤ) t) (by omega) (by omega)
  have t0 := (mul_eq_zero.mp eq).resolve_left (by omega)
  subst t
  simp only [zero_add] at h₃ h₄
  refine ⟨n,?_,?_,?_⟩
  · by_contra! h
    have hv := Nat.mul_le_mul_left H (show P+1 ≤ n by omega)
    rw [mul_add,mul_one,mul_comm H P] at hv
    have : (P : ℤ)*H+H ≤ (H : ℤ)*n := by exact_mod_cast hv
    have : (L : ℤ) ≤ (P : ℤ)*H := by exact_mod_cast hl
    omega
  · intro h
    by_contra! hn
    simp [show n=0 by omega] at h₃
    omega
  · rw [e,interval_range]
    simp only [zero_add]
    exact geo_step f z H hs x n

end GaussVanishing
