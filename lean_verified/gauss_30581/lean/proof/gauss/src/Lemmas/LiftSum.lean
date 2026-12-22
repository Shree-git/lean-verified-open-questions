import Lemmas.ShortTail

open Finset
namespace GaussVanishing

theorem fibre_lift_sum (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (p h : ℕ)
    (hp : 0 < p) (hh : 0 < h) (x : ℤ)
    (he : ∀ y : ℤ, (h : ℤ) ∣ y-x →
      fibre s f V (h*p) y = fibre s f V (h*p) x) :
    fibre s f V h x = (p : ℂ) * fibre s f V (h*p) x := by
  letI : NeZero p := ⟨hp.ne'⟩
  let g : ℤ → ZMod p := fun k => ((f k - x) / (h : ℤ) : ℤ)
  change ∑ k ∈ s with (h : ℤ) ∣ f k - x, V k = _
  rw [← sum_fiberwise _ g V]
  calc
    _ = ∑ _i : ZMod p, fibre s f V (h*p) x := by
      apply sum_congr rfl
      intro i _
      rw [← he (x+h*i.val) (by simp)]
      unfold fibre
      apply sum_congr _ fun _ _ => rfl
      ext k
      simp only [mem_filter, and_assoc]
      refine and_congr_right fun _ => ?_
      have hi : g k = i ↔ (p : ℤ) ∣ (f k - x) / (h : ℤ) - i.val := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
          eq_comm]
      rw [hi, Nat.cast_mul]
      have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
      constructor
      · rintro ⟨⟨a,ha⟩,b,hb⟩
        rw [ha, Int.mul_ediv_cancel_left _ hn] at hb
        refine ⟨b, ?_⟩
        linear_combination ha + (h : ℤ)*hb
      · rintro ⟨a,ha⟩
        have hq : f k - x = h*(i.val + (p : ℤ)*a) := by linear_combination ha
        rw [hq, Int.mul_ediv_cancel_left _ hn]
        exact ⟨dvd_mul_right _ _, by simp⟩
    _ = _ := by simp [ZMod.card]

theorem split_lifts (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (p j m : ℕ)
    (hp : p.Prime) (hm : 0 < m) (hc : Nat.Coprime p m)
    (hV : ∀ k ∈ s, V k ^ m = 1)
    (hz : ∑ k ∈ s, V k * root (p^(j+1)) ^ f k = 0) (x : ℤ) :
    fibre s f V (p^j) x = (p : ℂ) * fibre s f V (p^(j+1)) x := by
  rw [pow_succ]
  apply fibre_lift_sum s f V p (p^j) hp.pos (pow_pos hp.pos _) x
  intro y hy
  rw [← pow_succ]
  exact lift_eq s f V p j m hp hm hc hV hz y x (by simpa using hy)

end GaussVanishing
