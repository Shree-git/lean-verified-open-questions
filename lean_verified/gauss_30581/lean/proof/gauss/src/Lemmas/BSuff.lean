import Lemmas.BPower

/-! Sufficiency in assertion B: full periods and centred intervals give zero. -/

open Finset

noncomputable section

namespace GaussVanishing

theorem b_root_half' (T : ℕ) (hT : 0 < T) : root (2*T) ^ (T : ℤ) = -1 := by
  rw [← e_div]
  unfold e
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have h : (2 * (Real.pi : ℂ) * Complex.I *
      (((T : ℤ) : ℝ) / ((2*T : ℕ) : ℝ) : ℝ)) = Real.pi * Complex.I := by
    have h2 : ((T : ℤ) : ℝ) / ((2*T : ℕ) : ℝ) = 1/2 := by
      push_cast
      field_simp
    rw [h2]
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- A sum of the `B` shape vanishes over a full period or a centred interval. -/
theorem b_suff (T : ℕ) (hT : 0 < T) (u b : ℤ) (hb : Odd b) (hu : Even u ∨ 2 ∣ T)
    (d : ℤ) (hd : Odd d) (hdW : ((2*T : ℕ) : ℤ) ∣ u*d + b - (T : ℤ))
    (a : ℤ) (L : ℕ)
    (h : ((2*T : ℕ) : ℤ) ∣ (L : ℤ) ∨ ((2*T : ℕ) : ℤ) ∣ dcentre a L - d) :
    ∑ k ∈ interval a L, root (2*T) ^ quad u b k = 0 := by
  have hW : 0 < 2*T := by omega
  have hζ0 := b_root_ne (2*T)
  have hhalf := b_root_half' T hT
  obtain ⟨b₁, hb₁⟩ := hb
  rcases h with hL | hc
  · refine block_zero (fun k => root (2*T) ^ quad u b k) T 2 (-1) (by norm_num)
      (by norm_num) (fun k => ?_) a L ?_
    · show root (2*T) ^ quad u b (k + T) = -1 * root (2*T) ^ quad u b k
      have : root (2*T) ^ quad u b (k + T) = root (2*T) ^ (quad u b k + T) := by
        rw [root_eq _ hW]
        rcases hu with ⟨r, hr⟩ | ⟨r, hr⟩
        · refine ⟨u*k + r*T + b₁, ?_⟩
          unfold quad; rw [hb₁, hr]; push_cast; ring
        · refine ⟨u*k + u*r + b₁, ?_⟩
          unfold quad; rw [hb₁, hr]; push_cast; ring
      rw [this, zpow_add₀ hζ0, hhalf]; ring
    · exact Int.natCast_dvd_natCast.mp hL
  · set S := ∑ k ∈ interval a L, root (2*T) ^ quad u b k
    have href := interval_reflect (fun k => root (2*T) ^ quad u b k) a L
    have hneg : ∀ k : ℤ, root (2*T) ^ quad u b (dcentre a L - k) =
        -root (2*T) ^ quad u b k := by
      intro k
      have : root (2*T) ^ quad u b (dcentre a L - k) =
          root (2*T) ^ (quad u b k + T) := by
        rw [root_eq _ hW]
        obtain ⟨r, hr⟩ := hc
        obtain ⟨r', hr'⟩ := hdW
        obtain ⟨d₁, hd₁⟩ := hd
        have hD : dcentre a L = d + 2*T*r := by push_cast at hr; linarith
        have hub : u*d + b = T + 2*T*r' := by push_cast at hr'; linarith
        refine ⟨(d₁ + T*r - k) * (1 + 2*r' + 2*u*r) + r' + u*r, ?_⟩
        rw [show quad u b (dcentre a L - k) - (quad u b k + T) =
          (dcentre a L - k - k) * (u * (dcentre a L - k + k) + b) - T by
            rw [← b_quad_diff]; ring]
        rw [hD, show u * (d + 2*T*r - k + k) + b = (u*d + b) + 2*T*r*u by ring, hub, hd₁]
        push_cast
        ring
      rw [this, zpow_add₀ hζ0, hhalf]; ring
    have : S = -S := by
      calc S = ∑ k ∈ interval a L, root (2*T) ^ quad u b (dcentre a L - k) := href.symm
        _ = -S := by simp_rw [hneg]; rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by linear_combination this
    simpa using h2

end GaussVanishing
