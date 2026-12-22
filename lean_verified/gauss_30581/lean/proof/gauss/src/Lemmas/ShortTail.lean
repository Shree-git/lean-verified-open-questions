import Lemmas.Restrict
import Lemmas.SmallSum

namespace GaussVanishing
open Finset

theorem small_dvd {n x : ℤ} (h : n ∣ x) (lo : -n < x) (hi : x < n) : x = 0 := by
  by_contra hh
  have := Int.natAbs_le_of_dvd_ne_zero h hh
  omega

theorem short_unique (a : ℤ) (l p : ℕ) (hl : l < p) {x y : ℤ}
    (hx : x ∈ interval a l) (hy : y ∈ interval a l)
    (hd : (p : ℤ) ∣ x-y) : x = y := by
  rw [mem_interval] at hx hy
  exact sub_eq_zero.mp (small_dvd hd (by omega) (by omega))

theorem pair_card (a : ℤ) (l p : ℕ) (hl : l < p) (x : ℤ)
    (T : Finset ℤ) (hs : T ⊆ interval a l)
    (ht : ∀ y ∈ T, (p : ℤ) ∣ y-x ∨ (p : ℤ) ∣ y+x) : T.card ≤ 2 := by
  have h (z : ℤ) : (T.filter fun y => (p : ℤ) ∣ y-z).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu, h₁⟩ := mem_filter.mp hu
    obtain ⟨hv, h₂⟩ := mem_filter.mp hv
    exact short_unique a l p hl (hs hu) (hs hv) (by simpa using dvd_sub h₁ h₂)
  have he : T ⊆ (T.filter fun y => (p : ℤ) ∣ y-x) ∪ (T.filter fun y => (p : ℤ) ∣ y-(-x)) := by
    intro y hy
    simpa [mem_filter, hy] using ht y hy
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add (h x) (h (-x))))

-- Any cancelling pair in a gap must be reflected in the middle of that gap.
theorem tail_partner (V : ℤ → ℂ) (a B : ℤ) (l p : ℕ) (hl : l < p)
    (hgap : ∀ x ∈ interval a l, B < x ∧ x < B+p)
    (hB : (p : ℤ) ∣ B) (hn : ∀ x : ℤ, V x ≠ 0)
    (x : ℤ) (hx : x ∈ interval a l)
    (T : Finset ℤ) (hs : T ⊆ interval a l) (ht : x ∈ T)
    (hp : ∀ y ∈ T, (p : ℤ) ∣ y-x ∨ (p : ℤ) ∣ y+x)
    (hz : ∑ y ∈ T, V y = 0) :
    ∃ y ∈ interval a l, x+y = 2*B+p ∧ V x + V y = 0 := by
  have hh : ∃ y ∈ T, y ≠ x := by
    by_contra! h
    have he : T = {x} := by
      ext y
      rw [mem_singleton]
      exact ⟨h y, fun e => e.symm ▸ ht⟩
    rw [he, sum_singleton] at hz
    exact hn x hz
  obtain ⟨y,hy,hne⟩ := hh
  have hxy := (hp y hy).resolve_left (fun hd => hne (short_unique a l p hl (hs hy) hx hd))
  have eq : T = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simpa [hne.symm] using pair_card a l p hl x T hs hp
  rw [eq, sum_pair hne.symm] at hz
  refine ⟨y,hs hy,?_,hz⟩
  have hx' := hgap x hx
  have hy' := hgap y (hs hy)
  have hd : (p : ℤ) ∣ x+y-(2*B+p) := by
    rw [add_comm x y]
    exact dvd_sub hxy (dvd_add (dvd_mul_of_dvd_right hB _) (dvd_refl _))
  exact sub_eq_zero.mp (small_dvd hd (by omega) (by omega))

theorem tail_empty (V : ℤ → ℂ) (a B : ℤ) (l p : ℕ) (hl : l < p)
    (ho : Odd p) (hB : (p : ℤ) ∣ B) (hgap : ∀ x ∈ interval a l, B < x ∧ x < B+p)
    (hn : ∀ x : ℤ, V x ≠ 0) (hne : ∀ x : ℤ, V x + V (x+1) ≠ 0)
    (hz : ∀ x ∈ interval a l, ∃ T : Finset ℤ, T ⊆ interval a l ∧ x ∈ T ∧
       (∀ y ∈ T, (p : ℤ) ∣ y-x ∨ (p : ℤ) ∣ y+x) ∧ ∑ y ∈ T, V y = 0) : l = 0 := by
  have h (x : ℤ) (hx : x ∈ interval a l) :
      ∃ y ∈ interval a l, x+y = 2*B+p ∧ V x + V y = 0 := by
    obtain ⟨T,hs,ht,hp,he⟩ := hz x hx
    exact tail_partner V a B l p hl hgap hB hn x hx T hs ht hp he
  by_contra hl'
  obtain ⟨y,hy,ey,-⟩ := h a (mem_interval.mpr (by omega))
  obtain ⟨r,hr⟩ := ho
  rw [mem_interval] at hy
  obtain ⟨z,-,ez,hz'⟩ := h (B+r) (mem_interval.mpr (by omega))
  rw [show z = B+r+1 by omega] at hz'
  exact hne _ hz'

theorem adjacent_nonzero (θ : ℂ) (f : ℤ → ℤ) (m P : ℕ)
    (hm : 0 < m) (hP : 3 ≤ P) (hc : Nat.Coprime P m) (hθ : IsPrimitiveRoot θ P)
    (x : ℤ) : θ^x * root m ^ f x + θ^(x+1) * root m ^ f (x+1) ≠ 0 := by
  intro h
  have he := congrArg (fun z : ℂ => z ^ (2*m)) (eq_neg_of_add_eq_zero_left h)
  have hr (k : ℤ) : (root m ^ f k) ^ (2*m) = 1 := by
    rw [Nat.mul_comm, pow_mul, root_period m hm, one_pow]
  have hn : θ ≠ 0 := (hθ.isUnit (by omega)).ne_zero
  change (θ^x * root m ^ f x) ^ (2*m) = (-(θ^(x+1) * root m ^ f (x+1))) ^ (2*m) at he
  rw [Even.neg_pow (even_two_mul m), mul_pow, mul_pow, hr, hr, mul_one, mul_one,
    zpow_add₀ hn, zpow_one, mul_pow] at he
  have ht : θ^(2*m) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (2*m) (zpow_ne_zero x hn))
    rw [mul_one, ← he]
  have hd := hc.dvd_mul_right.mp ((hθ.pow_eq_one_iff_dvd _).mp ht)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

end GaussVanishing
