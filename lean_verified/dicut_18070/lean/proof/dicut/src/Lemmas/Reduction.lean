import Lemmas.Defs
import Lemmas.MinSub

/-!
# Reduction of the bisection number to out-degrees
-/

namespace TournamentPartition

open Finset
open scoped Classical

variable {n : ℕ}

/-- Out-degree of a vertex. -/
noncomputable def outDeg (T : Tournament n) (v : Fin n) : ℕ :=
  (univ.filter (fun u => T.arc v u)).card

theorem two_mul_choose_two (m : ℕ) : (2 * (m.choose 2 : ℤ)) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1]
    simp only [Nat.choose_one_right]
    push_cast
    linarith

theorem arcsFrom_eq (T : Tournament n) (X Y : Finset (Fin n)) :
    arcsFrom T X Y = ∑ u ∈ X, (Y.filter (fun v => T.arc u v)).card := by
  unfold arcsFrom
  have h : {p : Fin n × Fin n | p.1 ∈ X ∧ p.2 ∈ Y ∧ T.arc p.1 p.2} =
      ((X ×ˢ Y).filter (fun p => T.arc p.1 p.2) : Finset (Fin n × Fin n)) := by
    ext p
    simp [and_assoc]
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

/-- Arcs inside a vertex set. -/
theorem inside_arcs (T : Tournament n) (X : Finset (Fin n)) :
    ∑ u ∈ X, (X.filter (fun v => T.arc u v)).card = X.card.choose 2 := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert v X hv ih =>
    rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
    have h1 : (insert v X).filter (fun w => T.arc v w) = X.filter (fun w => T.arc v w) := by
      rw [Finset.filter_insert, if_neg (T.irrefl v)]
    have h2 : ∀ u ∈ X, ((insert v X).filter (fun w => T.arc u w)).card =
        (X.filter (fun w => T.arc u w)).card + (if T.arc u v then 1 else 0) := by
      intro u _
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem]
        simp [hv]
      · simp
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih, ← Finset.card_filter]
    have h3 : (X.filter (fun w => T.arc v w)).card + (X.filter (fun u => T.arc u v)).card
        = X.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hu
          have hne : v ≠ u := fun h => hv (h ▸ hu)
          rcases T.total v u hne with h | h
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, h⟩
      · rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact T.asymm _ _ h1 h2
    have hc : (X.card + 1).choose 2 = X.card + X.card.choose 2 := by
      rw [Nat.choose_succ_succ' X.card 1, Nat.choose_one_right]
    rw [hc]
    omega

theorem outDeg_split (T : Tournament n) (X : Finset (Fin n)) (u : Fin n) :
    outDeg T u = (X.filter (fun v => T.arc u v)).card + (Xᶜ.filter (fun v => T.arc u v)).card := by
  unfold outDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_compl]
    tauto
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1

theorem sum_outDeg (T : Tournament n) (X : Finset (Fin n)) :
    ∑ u ∈ X, outDeg T u = X.card.choose 2 + arcsFrom T X Xᶜ := by
  rw [arcsFrom_eq, ← inside_arcs T X, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => outDeg_split T X u

theorem sum_outDeg_univ (T : Tournament n) : ∑ u, outDeg T u = n.choose 2 := by
  have h := sum_outDeg T univ
  rw [arcsFrom_eq] at h
  simpa using h

/-- Sum of centred scores over a set. -/
noncomputable def scoreSum (T : Tournament (n)) (c : ℤ) (X : Finset (Fin n)) : ℤ :=
  ∑ v ∈ X, ((outDeg T v : ℤ) - c)

theorem out_low (T : Tournament n) (A : Finset (Fin n)) :
    (A.card.choose 2 : ℤ) ≤ ∑ v ∈ A, (outDeg T v : ℤ) := by
  have h := sum_outDeg T A
  have : (∑ v ∈ A, (outDeg T v : ℤ)) = ((∑ v ∈ A, outDeg T v : ℕ) : ℤ) := by push_cast; rfl
  rw [this, h]
  push_cast
  linarith [Int.natCast_nonneg (arcsFrom T A Aᶜ)]

/-- In-degree bound: `Σ_A ((n-1) - d⁺) ≥ C(|A|, 2)`. -/
theorem out_high (T : Tournament n) (A : Finset (Fin n)) :
    (A.card.choose 2 : ℤ) ≤ ∑ v ∈ A, ((n : ℤ) - 1 - outDeg T v) := by
  -- Σ_A d⁺ = total - Σ_{Aᶜ} d⁺ ≤ C(n,2) - C(|Aᶜ|,2)
  have htot := sum_outDeg_univ T
  have hc := out_low T Aᶜ
  have hsplit : ∑ v ∈ A, (outDeg T v : ℤ) + ∑ v ∈ Aᶜ, (outDeg T v : ℤ) = (n.choose 2 : ℤ) := by
    rw [Finset.sum_add_sum_compl, ← htot]
    push_cast; rfl
  have hcard : (A.card : ℤ) + (Aᶜ.card : ℤ) = n := by
    have := Finset.card_add_card_compl A
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have e1 := two_mul_choose_two A.card
  have e2 := two_mul_choose_two Aᶜ.card
  have e3 := two_mul_choose_two n
  nlinarith

theorem card_compl_odd {k : ℕ} (X : Finset (Fin (2 * k + 1))) :
    Xᶜ.card + X.card = 2 * k + 1 := by
  have := Finset.card_add_card_compl X
  simp only [Fintype.card_fin] at this
  omega

theorem two_arcs_out {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1))) :
    (2 * (arcsFrom T X Xᶜ : ℤ)) =
      (X.card : ℤ) * ((2 * k + 1 : ℤ) - X.card) + 2 * scoreSum T k X := by
  have h := sum_outDeg T X
  have h' : (∑ v ∈ X, (outDeg T v : ℤ)) = (X.card.choose 2 : ℤ) + arcsFrom T X Xᶜ := by
    exact_mod_cast h
  have e := two_mul_choose_two X.card
  unfold scoreSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h']
  push_cast at e ⊢
  nlinarith

theorem two_arcs_in {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1))) :
    (2 * (arcsFrom T Xᶜ X : ℤ)) =
      (X.card : ℤ) * ((2 * k + 1 : ℤ) - X.card) - 2 * scoreSum T k X := by
  have h := sum_outDeg T Xᶜ
  rw [compl_compl] at h
  have hc := card_compl_odd X
  have h' : (∑ v ∈ Xᶜ, (outDeg T v : ℤ)) = (Xᶜ.card.choose 2 : ℤ) + arcsFrom T Xᶜ X := by
    exact_mod_cast h
  have htot : ∑ v ∈ X, (outDeg T v : ℤ) + ∑ v ∈ Xᶜ, (outDeg T v : ℤ)
      = ((2 * k + 1).choose 2 : ℤ) := by
    rw [Finset.sum_add_sum_compl, ← sum_outDeg_univ T]
    push_cast; rfl
  have e1 := two_mul_choose_two Xᶜ.card
  have e2 := two_mul_choose_two (2 * k + 1)
  have hc' : (Xᶜ.card : ℤ) = 2 * k + 1 - X.card := by
    have : ((Xᶜ.card + X.card : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by rw [hc]
    push_cast at this; linarith
  unfold scoreSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hc'] at e1
  push_cast at e1 e2 h' htot ⊢
  nlinarith

/-- The cut identity for a vertex set of any size. -/
theorem two_cutValue {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1))) :
    (2 * (cutValue T X : ℤ)) =
      (X.card : ℤ) * ((2 * k + 1 : ℤ) - X.card) - 2 * |scoreSum T k X| := by
  have h1 := two_arcs_out T X
  have h2 := two_arcs_in T X
  unfold cutValue
  rcases le_total 0 (scoreSum T k X) with h | h
  · rw [abs_of_nonneg h]
    have : arcsFrom T Xᶜ X ≤ arcsFrom T X Xᶜ := by
      have : (arcsFrom T Xᶜ X : ℤ) ≤ arcsFrom T X Xᶜ := by linarith
      exact_mod_cast this
    rw [min_eq_right this]
    exact h2
  · rw [abs_of_nonpos h]
    have : arcsFrom T X Xᶜ ≤ arcsFrom T Xᶜ X := by
      have : (arcsFrom T X Xᶜ : ℤ) ≤ arcsFrom T Xᶜ X := by linarith
      exact_mod_cast this
    rw [min_eq_left this]
    linarith

theorem cutValue_le_partitionNumber (T : Tournament n) (X : Finset (Fin n)) :
    cutValue T X ≤ partitionNumber T := by
  unfold partitionNumber
  exact Finset.le_sup (Finset.mem_powerset.mpr (Finset.subset_univ _))

/-- Upper bound on `P(T)` from a bound for every vertex set. -/
theorem partition_upper {k : ℕ} (T : Tournament (2 * k + 1)) (c : ℕ)
    (h : ∀ X : Finset (Fin (2 * k + 1)),
      (X.card : ℤ) * ((2 * k + 1 : ℤ) - X.card) ≤ 2 * |scoreSum T k X| + c) :
    2 * partitionNumber T ≤ c := by
  have hb : ∀ X ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powerset, 2 * cutValue T X ≤ c := by
    intro X _
    have h2 := two_cutValue T X
    have h3 := h X
    have : ((2 * cutValue T X : ℕ) : ℤ) ≤ (c : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have : partitionNumber T ≤ c / 2 := by
    unfold partitionNumber
    apply Finset.sup_le
    intro X hX
    have := hb X hX
    omega
  omega

/-- If `2 P(T) ≤ c` then every vertex set satisfies the corresponding score bound. -/
theorem partition_lower_cex {k : ℕ} (T : Tournament (2 * k + 1)) (c : ℕ)
    (h : 2 * partitionNumber T ≤ c) (X : Finset (Fin (2 * k + 1))) :
    (X.card : ℤ) * ((2 * k + 1 : ℤ) - X.card) ≤ 2 * |scoreSum T k X| + c := by
  have h1 := cutValue_le_partitionNumber T X
  have h2 := two_cutValue T X
  have : (2 * cutValue T X : ℤ) ≤ c := by
    have : 2 * cutValue T X ≤ c := by omega
    exact_mod_cast this
  linarith

end TournamentPartition
