import Lemmas.Swap
import Lemmas.Layers

/-!
# Subsets of least sum and the balancing bound
-/

namespace TournamentPartition

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper bound for the sum of the `take` smallest entries of an integer list with `size`
entries and sum `total`: the value for the balanced list. -/
def least (size total take : ℤ) : ℤ :=
  if size = 0 then 0 else
    total / size * take + max 0 (take - size + (total - total / size * size))

theorem le_least (r A t θ S : ℤ) (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t ≤ r) (h1 : S ≤ t * θ)
    (h2 : (r - t) * θ ≤ A - S) : S ≤ least r A t := by
  unfold least
  rw [if_neg (ne_of_gt hr)]
  have hu0 : 0 ≤ A - A / r * r := by
    have := Int.emod_nonneg A (ne_of_gt hr)
    rw [Int.emod_def] at this
    linarith [mul_comm r (A / r)]
  have hu1 : A - A / r * r < r := by
    have := Int.emod_lt_of_pos A hr
    rw [Int.emod_def] at this
    linarith [mul_comm r (A / r)]
  generalize A / r = v at *
  have m1 := le_max_left (0 : ℤ) (t - r + (A - v * r))
  have m2 := le_max_right (0 : ℤ) (t - r + (A - v * r))
  rcases le_or_gt θ v with hθ | hθ
  · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hθ)]
  · have h3 : v + 1 ≤ θ := hθ
    nlinarith [mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr h3)]

theorem least_zero_nonneg (r A : ℤ) : 0 ≤ least r A 0 := by
  unfold least
  split_ifs
  · exact le_refl _
  · have := le_max_left (0 : ℤ) (0 - r + (A - A / r * r))
    linarith

/-- `T` is a subset of `G` of least `f`-sum among the subsets of its size. -/
def IsMinSub (f : ι → ℤ) (G T : Finset ι) : Prop :=
  T ⊆ G ∧ ∀ T' : Finset ι, T' ⊆ G → T'.card = T.card → ∑ v ∈ T, f v ≤ ∑ v ∈ T', f v

theorem exists_minSub (f : ι → ℤ) (G : Finset ι) (t : ℕ) (ht : t ≤ G.card) :
    ∃ T : Finset ι, IsMinSub f G T ∧ T.card = t := by
  have hne : (powersetCard t G).Nonempty := powersetCard_nonempty.mpr ht
  obtain ⟨T, hT, hmin⟩ := exists_min_image (powersetCard t G) (fun T => ∑ v ∈ T, f v) hne
  rw [mem_powersetCard] at hT
  exact ⟨T, ⟨hT.1, fun T' hT' hc => hmin T' (mem_powersetCard.mpr ⟨hT', by rw [hc, hT.2]⟩)⟩, hT.2⟩

theorem minSub_le {f : ι → ℤ} {G T : Finset ι} (h : IsMinSub f G T) {x y : ι} (hx : x ∈ T)
    (hy : y ∈ G) (hy' : y ∉ T) : f x ≤ f y := by
  have hsub : swp T x y ⊆ G := by
    intro e he
    unfold swp at he
    rcases mem_insert.mp he with rfl | he
    · exact hy
    · exact h.1 (mem_of_mem_erase he)
  have := h.2 (swp T x y) hsub (card_swp T x y hx hy')
  rw [sum_swp f T x y hx hy'] at this
  linarith

/-- **Balancing bound.** -/
theorem minSub_bound {f : ι → ℤ} {G T : Finset ι} (h : IsMinSub f G T) :
    ∑ v ∈ T, f v ≤ least G.card (∑ v ∈ G, f v) T.card := by
  have hcard := card_le_card h.1
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [sum_empty, card_empty, Nat.cast_zero]
    exact least_zero_nonneg _ _
  · obtain ⟨x0, hx0, hmax⟩ := exists_max_image T f hne
    have h1 : ∑ v ∈ T, f v ≤ T.card * f x0 := by
      have := sum_le_card_nsmul T f (f x0) hmax
      rwa [nsmul_eq_mul] at this
    have h2 : ((G \ T).card : ℤ) * f x0 ≤ ∑ v ∈ G \ T, f v := by
      have := card_nsmul_le_sum (G \ T) f (f x0)
        (fun y hy => minSub_le h hx0 (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2)
      rwa [nsmul_eq_mul] at this
    have h3 := sum_sdiff (f := f) h.1
    have h4 : ((G \ T).card : ℤ) = G.card - T.card := by
      rw [card_sdiff_of_subset h.1]
      push_cast [hcard]
      ring
    rw [h4] at h2
    have hpos : 0 < T.card := card_pos.mpr hne
    exact le_least _ _ _ (f x0) _ (by exact_mod_cast lt_of_lt_of_le hpos hcard)
      (by positivity) (by exact_mod_cast hcard) h1 (by linarith)

end TournamentPartition
