import Lemmas.Conclude
import Lemmas.Summary

/-!
# The lower bound from the numeric hypotheses

If `NumHyp k (E k - 2)` holds then every tournament of order `2k + 1` has `2 P(T) ≥ k² + E(k)`.
-/

namespace TournamentPartition

open Finset
open scoped Classical

theorem even_sq_add_E (k : ℕ) : Even (k ^ 2 + E k) := by
  have h1 := E_parity k
  rw [Nat.even_add] at h1 ⊢
  rw [Nat.even_pow' (by norm_num)]
  exact h1

/-- The level bounds for a tournament with `2 P(T) ≤ k² + D`. -/
theorem levels_of_bound {k : ℕ} (T : Tournament (2 * k + 1)) (D : ℤ) (c : ℕ)
    (hc : (c : ℤ) = (k : ℤ) ^ 2 + D) (hP : 2 * partitionNumber T ≤ c)
    (X : Finset (Fin (2 * k + 1))) (g : ℕ) (hsz : X.card + g = k ∨ X.card = k + 1 + g) :
    (k : ℤ) - Dl D g ≤ 2 * |∑ v ∈ X, ((outDeg T v : ℤ) - k)| := by
  have h := partition_lower_cex T c hP X
  rw [hc] at h
  unfold scoreSum at h
  unfold Dl
  rcases hsz with hsz | hsz
  · have : (X.card : ℤ) = k - g := by omega
    rw [this] at h
    nlinarith
  · have : (X.card : ℤ) = k + 1 + g := by omega
    rw [this] at h
    nlinarith

theorem lower_of_numhyp (k : ℕ) (hN : NumHyp k ((E k : ℤ) - 2)) (T : Tournament (2 * k + 1)) :
    k ^ 2 + E k ≤ 2 * partitionNumber T := by
  by_contra hlt
  push Not at hlt
  have hD0 := hN.1
  have hkD : 2 * ((E k : ℤ) - 2) < k := by linarith [hN.2.1]
  obtain ⟨r, hr⟩ := even_sq_add_E k
  have hE2 : 2 ≤ E k := by
    have : (2 : ℤ) ≤ E k := by linarith
    exact_mod_cast this
  have hP : 2 * partitionNumber T ≤ k ^ 2 + E k - 2 := by omega
  have hc : ((k ^ 2 + E k - 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 + ((E k : ℤ) - 2) := by
    push_cast [show 2 ≤ k ^ 2 + E k by omega]
    ring
  have hh := levels_of_bound T _ _ hc hP
  have hcex : ∀ X : Finset (Fin (2 * k + 1)), X.card = k →
      (k : ℤ) - ((E k : ℤ) - 2) ≤ 2 * |scoreSum T k X| := by
    intro X hX
    have := hh X 0 (by omega)
    unfold Dl at this
    unfold scoreSum
    simpa using this
  have C := cex_of_tournament T _ hcex
  have hE : ((E k : ℤ) - 2) + 2 = E k := by ring
  rcases core_blocks hD0 hkD C with hB | hB
  · obtain ⟨L, J, s, h1, h2, h3, h4, h5, h6, h7⟩ := hB
    exact Ctx.no_ctx ⟨C, h1, h2, h3, h4, h5, h6, h7, hh⟩ hN hE
  · obtain ⟨L, J, s, h1, h2, h3, h4, h5, h6, h7⟩ := hB
    refine Ctx.no_ctx (z := fun v => -((outDeg T v : ℤ) - k))
      ⟨C.neg, h1, h2, h3, h4, h5, h6, h7, fun X g hs => ?_⟩ hN hE
    rw [sum_neg_distrib, abs_neg]
    exact hh X g hs

end TournamentPartition
