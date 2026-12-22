import Lemmas.ReduceChar

open Finset
namespace GaussVanishing

variable {K : Type} [Field K]

def firstAt (w : ℕ) (a x : ℤ) := a + (x-a) % w
def slice (w : ℕ) (a : ℤ) (L : ℕ) (z : K) (x : ℤ) :=
  ∑ k ∈ interval a L with (w : ℤ) ∣ k-x, z^k

theorem first_bounds (w : ℕ) (hw : 0 < w) (a x : ℤ) :
    a ≤ firstAt w a x ∧ firstAt w a x < a+w ∧ (w : ℤ) ∣ firstAt w a x-x := by
  have hw' : (0 : ℤ) < w := by omega
  have hl := Int.emod_nonneg (x-a) hw'.ne'
  have hu := Int.emod_lt_of_pos (x-a) hw'
  unfold firstAt
  refine ⟨by omega,by omega, -((x-a)/w), ?_⟩
  linear_combination Int.emod_add_mul_ediv (x-a) (w : ℤ)

theorem first_eq (w : ℕ) (hw : 0 < w) (a x y : ℤ)
    (hl : a ≤ y) (hu : y < a+w) (hd : (w : ℤ) ∣ y-x) : firstAt w a x = y := by
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds w hw a x
  exact sub_eq_zero.mp (small_dvd (by simpa using dvd_sub h₃ hd : (w : ℤ) ∣ firstAt w a x-y)
    (by omega) (by omega))

theorem first_succ (w : ℕ) (hw : 0 < w) (a x : ℤ)
    (hn : ¬(w : ℤ) ∣ x+1-a) : firstAt w a (x+1) = firstAt w a x + 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds w hw a x
  refine first_eq w hw _ _ _ (by omega) ?_ (by simpa using h₃)
  by_contra! h
  apply hn
  convert dvd_sub (dvd_refl (w : ℤ)) h₃ using 1
  omega

theorem slice_add (w : ℕ) (a : ℤ) (L M : ℕ) (z : K) (x : ℤ) :
    slice w a (L+M) z x = slice w a L z x + slice w (a+L) M z x := by
  have hu : interval a (L+M) = interval a L ∪ interval (a+L) M := by
    ext k
    simp only [mem_union,mem_interval]; omega
  have hd : Disjoint (interval a L) (interval (a+L) M) := by
    rw [disjoint_left]
    intro k h₁ h₂
    rw [mem_interval] at h₁ h₂
    omega
  unfold slice
  simp_rw [sum_filter]
  rw [hu,sum_union hd]

theorem slice_short (w : ℕ) (hw : 0 < w) (a : ℤ) (L : ℕ) (hl : L ≤ w)
    (z : K) (x : ℤ) :
    slice w a L z x = if firstAt w a x < a+L then z^firstAt w a x else 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_bounds w hw a x
  have he : ((interval a L).filter fun k => (w : ℤ) ∣ k-x) =
      if firstAt w a x < a+L then {firstAt w a x} else ∅ := by
    ext k
    have hh (h : k ∈ interval a L) (hd : (w : ℤ) ∣ k-x) : firstAt w a x = k :=
      first_eq w hw a x k (mem_interval.mp h).1 (by have := (mem_interval.mp h).2; omega) hd
    split_ifs with h
    · rw [mem_filter,mem_singleton]
      exact ⟨fun e => (hh e.1 e.2).symm, fun e => by subst k; exact ⟨mem_interval.mpr ⟨h₁,h⟩, h₃⟩⟩
    · simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨ha,hd⟩
      have := hh ha hd
      rw [mem_interval] at ha
      omega
  unfold slice
  rw [he]
  split <;> simp

theorem slice_shift (w : ℕ) (a : ℤ) (L : ℕ) (z : K) (hz : z ≠ 0) (x : ℤ) :
    slice w (a+w) L z x = z^w * slice w a L z x := by
  unfold slice
  rw [mul_sum]
  refine sum_nbij' (fun k => k-(w : ℤ)) (fun k => k+(w : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter,mem_interval] at hk ⊢
    refine ⟨by omega, ?_⟩
    convert dvd_sub hk.2 (dvd_refl (w : ℤ)) using 1
    ring
  · intro k hk
    simp only [mem_filter,mem_interval] at hk ⊢
    refine ⟨by omega, ?_⟩
    convert dvd_add hk.2 (dvd_refl (w : ℤ)) using 1
    ring
  · intro k _; ring
  · intro k _; ring
  · intro k _
    rw [← zpow_natCast, ← zpow_add₀ hz]
    congr 1; ring

theorem slice_formula (w : ℕ) (hw : 0 < w) (a : ℤ) (L : ℕ) (z : K)
    (hz : z ≠ 0) (x : ℤ) :
    (1-z^w) * slice w a L z x = z^firstAt w a x - z^firstAt w (a+L) x := by
  have e := slice_add w a w L z x
  rw [Nat.add_comm, slice_add, slice_shift w a L z hz] at e
  have he (b : ℤ) : slice w b w z x = z^firstAt w b x := by
    rw [slice_short w hw b w le_rfl, if_pos (first_bounds w hw b x).2.1]
  rw [he, he] at e
  linear_combination e

end GaussVanishing
