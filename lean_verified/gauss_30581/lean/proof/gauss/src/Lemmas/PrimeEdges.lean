import Lemmas.NineA

namespace GaussVanishing
variable {K : Type} [Field K]

theorem prime_edges (p P : ℕ) (hp : p.Prime) (ho : Odd p) (hP : 3 ≤ P)
    (hc : Nat.Coprime P p) (a : ℤ) (L : ℕ) (hl : 2*L ≤ P*p) (hL : 0 < L)
    (z : K) (hz : IsPrimitiveRoot z P) (he : Paired p p a L z) : False := by
  have hn := (hz.isUnit (by omega)).ne_zero
  have hzero := he.2 rfl
  have hbound := mt (slice_nonzero p P hp.pos hP hc a L hl z hz 0) (not_not.mpr hzero)
  let B := firstAt p a 0 - p
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds p hp.pos a 0
  have hB : (p : ℤ) ∣ B := dvd_sub (by simpa using h₃) (dvd_refl _)
  have ht : L ≤ p := by omega
  have hgap (x : ℤ) (hx : a ≤ x) (hx' : x < a+L) : B < x ∧ x < B+p := by
    unfold B; omega
  have pair (x : ℤ) (hx : a ≤ x) (hx' : x < a+L) :
      ∃ y : ℤ, a ≤ y ∧ y < a+L ∧ x+y = 2*B+p ∧ z^x + z^y = 0 := by
    have g := hgap x hx hx'
    have hu : ¬(p : ℤ) ∣ x := by
      intro hd
      have := small_dvd (dvd_sub hd hB) (by omega) (by omega)
      omega
    have he' := he.1 x hu
    rw [slice_short p hp.pos a L ht, slice_short p hp.pos a L ht,
      first_eq p hp.pos a x x hx (by omega) (by simp), if_pos hx'] at he'
    split at he'
    · rename_i hy
      obtain ⟨ha,_,hd⟩ := first_bounds p hp.pos a (-x)
      have hgy := hgap _ ha hy
      refine ⟨_,ha,hy,?_,he'⟩
      have hh : (p : ℤ) ∣ x+firstAt p a (-x)-(2*B+p) := by
        apply dvd_sub _ (dvd_add (dvd_mul_of_dvd_right hB _) (dvd_refl _))
        convert hd using 1
        ring
      exact sub_eq_zero.mp (small_dvd hh (by omega) (by omega))
    · rw [add_zero] at he'
      exact (zpow_ne_zero x hn he').elim
  obtain ⟨y,hy,hy',eq,-⟩ := pair a le_rfl (by omega)
  obtain ⟨r,hr⟩ := ho
  obtain ⟨t,-,-,eq',he'⟩ := pair (B+r) (by omega) (by omega)
  rw [show t = B+r+1 by omega,zpow_add₀ hn (B+r) 1,zpow_one,← mul_one_add] at he'
  have hh := (mul_eq_zero.mp he').resolve_left (zpow_ne_zero _ hn)
  have hh' := eq_neg_of_add_eq_zero_right hh
  exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) (by rw [hh']; ring)

theorem paired_dvd (p j P : ℕ) (hp : p.Prime) (ho : Odd p) (hP : 3 ≤ P)
    (hc : Nat.Coprime P (p^(j+1))) (a : ℤ) (L : ℕ) (hd : P*p^j ∣ L)
    (z : K) (hz : IsPrimitiveRoot z P) (he : Paired p (p^(j+1)) a L z)
    (hten : P=4 → (10 : K) ≠ 0) : P*p^(j+1) ∣ L := by
  rw [pow_succ'] at hc he ⊢
  by_contra hn
  obtain ⟨b,r,hlo,hhi,hdiv,hb⟩ := normalize_pair p (p^j) P hp.pos (pow_pos hp.pos _)
    hP hc z hz a L hd he hn
  have hp' := hp.odd_iff.mp ho
  have hj : j ≠ 0 := by
    intro eq
    subst j
    simp only [pow_zero,mul_one] at hc hb hlo hhi
    exact prime_edges p P hp ho hP hc b r hhi (by omega) z hz hb
  by_cases h : p = 3 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := h
    exact nine_impossible P hP hc b r z hz hb hhi hlo hdiv hten
  have hpow : 5 ≤ p^j := by
    by_cases h3 : p = 3
    · have := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j)
      rw [h3] at *
      omega
    · have hh := Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ j)
      obtain ⟨t,hr⟩ := ho
      rw [pow_one] at hh
      omega
  exact large_edges (p*p^j) p P (by nlinarith) hP hp' hc b r hhi (by nlinarith) z hz hb

end GaussVanishing
