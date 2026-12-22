import Lemmas.Endpoint

namespace GaussVanishing
open Finset

theorem quad_diff (u b x y : ℤ) :
    quad u b x - quad u b y = (x-y)*(u*(x+y)+b) := by unfold quad; ring

theorem quad_dvd (u b x y d : ℤ) (h : d ∣ x-y) :
    d ∣ quad u b x - quad u b y := by
  rw [quad_diff]; exact dvd_mul_of_dvd_left h _

theorem odd_of_gcd (u : ℤ) (W : ℕ) (hu : Int.gcd u W = 1) (hw : 2 ∣ W) : Odd u := by
  have e := Int.gcd_eq_gcd_ab u W
  rw [hu, Nat.cast_one] at e
  have h : (2 : ℤ) ∣ W := by exact_mod_cast hw
  by_contra hne
  have he := Int.not_odd_iff_even.mp hne
  have hd := dvd_add (dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) (u.gcdA W))
    (dvd_mul_of_dvd_left h (u.gcdB W))
  rw [← e] at hd
  norm_num at hd

theorem period_dvd (s W : ℕ) (b : ℤ) (n : ℕ) (hw : W = 2^s*n) :
    period s W b ∣ W := by
  unfold period
  split
  · rename_i h
    have hs : 0 < s := by omega
    have h2 : 2 ∣ W := hw ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hs.ne') n
    exact ⟨2, (Nat.div_mul_cancel h2).symm⟩
  · exact dvd_refl _

theorem period_mul (s m n t : ℕ) (b : ℤ) (hm : m = 2^s*n) :
    period s (t*m) b = t * period s m b := by
  unfold period
  split
  · rename_i h
    have hs : 0 < s := by omega
    have h2 : 2 ∣ m := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hs.ne') n
    exact Nat.mul_div_assoc t h2
  · rfl

theorem period_parity (s m : ℕ) (b c : ℤ) (he : Even (b-c)) :
    period s m b = period s m c := by
  have h' : Even b ↔ Even c := by
    simp only [even_iff_two_dvd] at he ⊢
    omega
  have h : Odd b ↔ Odd c := by rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd,h']
  simp only [period,h,h']

theorem period_quad (s W n : ℕ) (u b : ℤ) (hn : Odd n) (hw : W = 2^s*n)
    (hu : Int.gcd u W = 1) (k : ℤ) :
    (W : ℤ) ∣ quad u b (k+period s W b) - quad u b k := by
  unfold period
  split
  · rename_i h
    have hs : 0 < s := by omega
    have h2 : 2 ∣ W := hw ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hs.ne') n
    have ho := odd_of_gcd u W hu h2
    have he : Even (u*((W/2 : ℕ) : ℤ)+b) := by
      rcases h with ⟨rfl,hb⟩|⟨hs',hb⟩
      · have hn' : Odd (((W/2 : ℕ)) : ℤ) := by simpa [hw] using hn
        exact (ho.mul hn').add_odd hb
      · have hf : 4 ∣ W := hw ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hs') n
        have hh : Even (((W/2 : ℕ)) : ℤ) := by
          rw [even_iff_two_dvd]; omega
        exact (hh.mul_left u).add hb
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp he
    have heq : (W : ℤ) = 2*((W/2 : ℕ) : ℤ) := by omega
    refine ⟨u*k+v, ?_⟩
    unfold quad
    linear_combination ((W/2 : ℕ) : ℤ)*hv - (u*k+v)*heq
  · exact quad_dvd _ _ _ _ _ (by simp)

theorem period_quad_mul (s m n t : ℕ) (u b : ℤ) (hn : Odd n) (hm : m = 2^s*n)
    (hu : Int.gcd u m = 1) (k : ℤ) :
    (m : ℤ) ∣ quad u b (k+↑(t*period s m b)) - quad u b k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Nat.cast_add, ← add_assoc]
    simpa using dvd_add (period_quad s m n u b hn hm hu (k+↑(t*period s m b))) ih

theorem phase_shift (θ : ℂ) (u b : ℤ) (W T : ℕ)
    (hw : 0 < W) (ht : θ ≠ 0) (k : ℤ)
    (hd : (W : ℤ) ∣ quad u b (k+T) - quad u b k) :
    θ^(k+T) * root W ^ quad u b (k+T) = θ^T * (θ^k * root W ^ quad u b k) := by
  rw [(root_eq W hw _ _).mpr hd, zpow_add₀ ht, zpow_natCast]
  ring

theorem suffA (s n W : ℕ) (hn : Odd n) (hw : W = 2^s*n)
    (u b : ℤ) (hu : Int.gcd u W = 1) (θ : ℂ) (P : ℕ)
    (hθ : IsPrimitiveRoot θ P) (hp : 3 ≤ P) (hc : Nat.Coprime P W)
    (a : ℤ) (L : ℕ) (hd : P * period s W b ∣ L) :
    twistedSum θ u b W a L = 0 := by
  have hn' : 0 < n := by obtain ⟨r,hr⟩ := hn; omega
  have hw' : 0 < W := by rw [hw]; positivity
  have ht := (hθ.isUnit (by omega)).ne_zero
  have hz := hθ.pow_of_coprime _ (hc.of_dvd_right (period_dvd s W b n hw)).symm
  rw [twisted_eq]
  exact block_zero _ _ _ _ hz.pow_eq_one (hz.ne_one (by omega))
    (fun k => phase_shift θ u b W _ hw' ht k (period_quad s W n u b hn hw hu k)) a L hd

end GaussVanishing
