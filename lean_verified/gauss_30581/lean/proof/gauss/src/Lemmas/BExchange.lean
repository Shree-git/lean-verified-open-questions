import Lemmas.BSuff

/-! Assertion B: reflection symmetry and the exchange of length and centre offset. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_reflect_term (T : ℕ) (hT : 0 < T) (u b d : ℤ) (hd : Odd d)
    (hdW : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ)) (k : ℤ) :
    root (2*T) ^ quad u b (d - k) = - root (2*T) ^ quad u b k := by
  have hW : 0 < 2*T := by omega
  have hhalf := b_root_half' T hT
  have h1 : root (2*T) ^ quad u b (d - k) = root (2*T) ^ (quad u b k + T) := by
    rw [root_eq _ hW]
    obtain ⟨c, hc⟩ := hdW
    obtain ⟨m, hm⟩ := hd
    have hq := b_quad_diff u b (d - k) k
    refine ⟨(d - 2*k) * c + m - k, ?_⟩
    have e1 : u * (d - k + k) + b = (2*T : ℕ) * c + T := by
      have : u * (d - k + k) + b = u*d + b := by ring
      rw [this]; linarith
    rw [show quad u b (d - k) - (quad u b k + T) =
      (quad u b (d - k) - quad u b k) - T by ring, hq, e1, hm]
    push_cast; ring
  rw [h1, zpow_add₀ (b_root_ne _), hhalf]; ring

theorem b_reflect_zero (T : ℕ) (hT : 0 < T) (u b d : ℤ) (hd : Odd d)
    (hdW : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ)) (s : Finset ℤ)
    (hs : ∀ k ∈ s, d - k ∈ s) :
    ∑ k ∈ s, root (2*T) ^ quad u b k = 0 := by
  have h : ∑ k ∈ s, root (2*T) ^ quad u b k = ∑ k ∈ s, root (2*T) ^ quad u b (d - k) := by
    refine Finset.sum_nbij' (fun k => d - k) (fun k => d - k) hs hs
      (fun k _ => by ring) (fun k _ => by ring) (fun k _ => ?_)
    simp
  have h2 : ∑ k ∈ s, root (2*T) ^ quad u b (d - k) = - ∑ k ∈ s, root (2*T) ^ quad u b k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => b_reflect_term T hT u b d hd hdW k
  rw [h2] at h
  have : (2 : ℂ) * ∑ k ∈ s, root (2*T) ^ quad u b k = 0 := by linear_combination h
  simpa using this

theorem exchangeB (T : ℕ) (hT : 0 < T) (u b d : ℤ) (hd : Odd d)
    (hdW : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ)) (A : ℤ) (L : ℕ)
    (hz : ∑ k ∈ interval A L, root (2*T) ^ quad u b k = 0) :
    ∃ (A' : ℤ) (L' : ℕ), ∑ k ∈ interval A' L', root (2*T) ^ quad u b k = 0 ∧
      ((2*T : ℕ) : ℤ) ∣ (L' : ℤ) - (dcentre A L - d) ∧
      ((2*T : ℕ) : ℤ) ∣ (dcentre A' L' - d) - (L : ℤ) := by
  set c : ℤ := |d| + 2*|A| + 1 with hc
  set d' : ℤ := d - ((2*T : ℕ) : ℤ) * c with hd'
  have hTz : (1 : ℤ) ≤ ((2*T : ℕ) : ℤ) := by push_cast; omega
  have hc0 : 0 ≤ c := by positivity
  have hle : d' ≤ 2*A - 1 := by
    have : c ≤ ((2*T : ℕ) : ℤ) * c := le_mul_of_one_le_left hc0 hTz
    have h1 := le_abs_self d
    have h2 := neg_abs_le A
    linarith
  have hodd : Odd d' := by
    rw [hd']
    have : Even (((2*T : ℕ) : ℤ) * c) := ⟨T * c, by push_cast; ring⟩
    exact hd.sub_even this
  have hdW' : ((2*T : ℕ) : ℤ) ∣ u*d' + b - (T : ℤ) := by
    have : u*d' + b - (T : ℤ) = (u*d + b - (T : ℤ)) - ((2*T : ℕ) : ℤ) * (c*u) := by
      rw [hd']; ring
    rw [this]; exact dvd_sub hdW (dvd_mul_right _ _)
  set A' : ℤ := d' - A + 1 with hA'
  set L' : ℕ := (2*A + L - 1 - d').toNat with hL'
  have hL'z : (L' : ℤ) = 2*A + L - 1 - d' := by
    rw [hL']; apply Int.toNat_of_nonneg; omega
  refine ⟨A', L', ?_, ?_, ?_⟩
  · have hsplit : interval A' L' = Finset.Ico A' A ∪ interval A L := by
      unfold interval
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1; omega
    have hdisj : Disjoint (Finset.Ico A' A) (interval A L) := by
      unfold interval; exact Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, Finset.sum_union hdisj, hz, add_zero]
    refine b_reflect_zero T hT u b d' hodd hdW' _ fun k hk => ?_
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · rw [hL'z]
    refine ⟨c, ?_⟩
    unfold dcentre; rw [hd']; ring
  · refine ⟨-c, ?_⟩
    unfold dcentre; rw [hL'z, hA', hd']; ring

end GaussVanishing
