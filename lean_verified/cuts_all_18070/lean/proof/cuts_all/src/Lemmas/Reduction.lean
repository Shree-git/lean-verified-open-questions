import Lemmas.Defs

/-!
# Reduction of the bisection number to out-degrees
-/

namespace TournamentBisection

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

theorem two_arcs_out {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1)))
    (hX : X.card = k) :
    (2 * (arcsFrom T X Xᶜ : ℤ)) = k * (k + 1) + 2 * scoreSum T k X := by
  have h := sum_outDeg T X
  have h' : (∑ v ∈ X, (outDeg T v : ℤ)) = (X.card.choose 2 : ℤ) + arcsFrom T X Xᶜ := by
    exact_mod_cast h
  have e := two_mul_choose_two X.card
  unfold scoreSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h', hX]
  rw [hX] at e
  nlinarith

theorem two_arcs_in {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1)))
    (hX : X.card = k) :
    (2 * (arcsFrom T Xᶜ X : ℤ)) = k * (k + 1) - 2 * scoreSum T k X := by
  have h := sum_outDeg T Xᶜ
  rw [compl_compl] at h
  have hc : Xᶜ.card = k + 1 := by
    have := Finset.card_add_card_compl X
    simp only [Fintype.card_fin] at this
    omega
  have h' : (∑ v ∈ Xᶜ, (outDeg T v : ℤ)) = (Xᶜ.card.choose 2 : ℤ) + arcsFrom T Xᶜ X := by
    exact_mod_cast h
  have htot : ∑ v ∈ X, (outDeg T v : ℤ) + ∑ v ∈ Xᶜ, (outDeg T v : ℤ)
      = ((2 * k + 1).choose 2 : ℤ) := by
    rw [Finset.sum_add_sum_compl, ← sum_outDeg_univ T]
    push_cast; rfl
  have e1 := two_mul_choose_two Xᶜ.card
  have e2 := two_mul_choose_two (2 * k + 1)
  unfold scoreSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hX]
  rw [hc] at e1 h'
  push_cast at e1 e2 h' htot
  nlinarith

theorem two_cutValue {k : ℕ} (T : Tournament (2 * k + 1)) (X : Finset (Fin (2 * k + 1)))
    (hX : X.card = k) :
    (2 * (cutValue T X : ℤ)) = k * (k + 1) - 2 * |scoreSum T k X| := by
  have h1 := two_arcs_out T X hX
  have h2 := two_arcs_in T X hX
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

theorem half_odd (k : ℕ) : (2 * k + 1) / 2 = k := by omega

/-- Lower bound on `ℬ(T)` from one good vertex set. -/
theorem lower_of_exists {k : ℕ} (T : Tournament (2 * k + 1)) (c : ℕ)
    (h : ∃ X : Finset (Fin (2 * k + 1)), X.card = k ∧ 2 * |scoreSum T k X| + c ≤ k + 1) :
    k ^ 2 + c ≤ 2 * bisectionNumber T + 1 := by
  obtain ⟨X, hX, hS⟩ := h
  have hle : cutValue T X ≤ bisectionNumber T := by
    unfold bisectionNumber
    apply Finset.le_sup
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [half_odd]; exact hX⟩
  have h2 := two_cutValue T X hX
  have : ((k ^ 2 + c : ℕ) : ℤ) ≤ ((2 * bisectionNumber T + 1 : ℕ) : ℤ) := by
    have hle' : (cutValue T X : ℤ) ≤ bisectionNumber T := by exact_mod_cast hle
    push_cast
    nlinarith
  exact_mod_cast this

/-- Upper bound on `ℬ(T)` when every vertex set of size `k` is unbalanced. -/
theorem upper_of_forall {k : ℕ} (T : Tournament (2 * k + 1)) (c : ℕ)
    (h : ∀ X : Finset (Fin (2 * k + 1)), X.card = k → (k : ℤ) + 1 ≤ 2 * |scoreSum T k X| + c) :
    2 * bisectionNumber T + 1 ≤ k ^ 2 + c := by
  have hb : ∀ X ∈ Finset.powersetCard ((2 * k + 1) / 2) (Finset.univ : Finset (Fin (2 * k + 1))),
      2 * cutValue T X + 1 ≤ k ^ 2 + c := by
    intro X hX
    rw [Finset.mem_powersetCard, half_odd] at hX
    have h2 := two_cutValue T X hX.2
    have h3 := h X hX.2
    have : ((2 * cutValue T X + 1 : ℕ) : ℤ) ≤ ((k ^ 2 + c : ℕ) : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hsup : bisectionNumber T ≤ (k ^ 2 + c - 1) / 2 := by
    unfold bisectionNumber
    apply Finset.sup_le
    intro X hX
    have := hb X hX
    omega
  have hpos : 1 ≤ k ^ 2 + c := by
    have hX0 : ∃ X : Finset (Fin (2 * k + 1)), X.card = k := by
      obtain ⟨X, _, hX⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * k + 1))))
        (n := k) (by simp; omega)
      exact ⟨X, hX⟩
    obtain ⟨X, hX⟩ := hX0
    have := hb X (by rw [Finset.mem_powersetCard, half_odd]; exact ⟨Finset.subset_univ _, hX⟩)
    omega
  omega

end TournamentBisection
