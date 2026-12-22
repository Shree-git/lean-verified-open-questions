import Lemmas.Reduction
import Lemmas.EArith

/-!
# Landau's theorem, subset form

A function `d` on the vertices with `Σ_A d ≥ C(|A|, 2)` for every vertex set `A` and
`Σ d = C(n, 2)` is the out-degree function of a tournament.
-/

namespace TournamentPartition

open Finset
open scoped Classical

variable {n : ℕ}

/-- Reverse the arc `u → x`. -/
def Tournament.flip (T : Tournament n) (u x : Fin n) (h : T.arc u x) : Tournament n where
  arc a b := (a = x ∧ b = u) ∨ (T.arc a b ∧ ¬ (a = u ∧ b = x))
  irrefl := by
    intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have : u = x := h2.symm.trans h1
      subst this
      exact T.irrefl _ h
    · exact T.irrefl _ h1
  asymm := by
    intro a b hab hba
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hba with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have : u = x := h4.symm.trans h1
        subst this
        exact T.irrefl _ h
      · exact h4 ⟨h2, h1⟩
    · rcases hba with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h2 ⟨h4, h3⟩
      · exact T.asymm _ _ h1 h3
  total := by
    intro a b hab
    by_cases h1 : a = u ∧ b = x
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · by_cases h2 : b = u ∧ a = x
      · exact Or.inl (Or.inl ⟨h2.2, h2.1⟩)
      · rcases T.total a b hab with h3 | h3
        · exact Or.inl (Or.inr ⟨h3, h1⟩)
        · exact Or.inr (Or.inr ⟨h3, h2⟩)

theorem arc_ne (T : Tournament n) {u x : Fin n} (h : T.arc u x) : u ≠ x := by
  rintro rfl
  exact T.irrefl _ h

theorem flip_outDeg_u (T : Tournament n) (u x : Fin n) (h : T.arc u x) :
    outDeg (T.flip u x h) u + 1 = outDeg T u := by
  have hne := arc_ne T h
  unfold outDeg
  have hs : (univ.filter (fun y => (T.flip u x h).arc u y)) =
      (univ.filter (fun y => T.arc u y)).erase x := by
    ext y
    rw [mem_erase, mem_filter, mem_filter]
    change (y ∈ univ ∧ ((u = x ∧ y = u) ∨ (T.arc u y ∧ ¬ (u = u ∧ y = x)))) ↔ (y ≠ x ∧ y ∈ univ ∧ T.arc u y)
    constructor
    · rintro ⟨-, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
      · exact absurd h1 hne
      · exact ⟨fun hy => h2 ⟨rfl, hy⟩, mem_univ _, h1⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨mem_univ _, Or.inr ⟨h2, fun h3 => h1 h3.2⟩⟩
  rw [hs, card_erase_of_mem (by simp [h])]
  have : 0 < (univ.filter (fun y => T.arc u y)).card :=
    card_pos.mpr ⟨x, by simp [h]⟩
  omega

theorem flip_outDeg_x (T : Tournament n) (u x : Fin n) (h : T.arc u x) :
    outDeg (T.flip u x h) x = outDeg T x + 1 := by
  have hne := arc_ne T h
  unfold outDeg
  have hs : (univ.filter (fun y => (T.flip u x h).arc x y)) =
      insert u (univ.filter (fun y => T.arc x y)) := by
    ext y
    rw [mem_insert, mem_filter, mem_filter]
    change (y ∈ univ ∧ ((x = x ∧ y = u) ∨ (T.arc x y ∧ ¬ (x = u ∧ y = x)))) ↔ (y = u ∨ y ∈ univ ∧ T.arc x y)
    constructor
    · rintro ⟨-, ⟨-, h1⟩ | ⟨h1, -⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨mem_univ _, h1⟩
    · rintro (h1 | ⟨-, h1⟩)
      · exact ⟨mem_univ _, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨mem_univ _, Or.inr ⟨h1, fun h3 => hne h3.1.symm⟩⟩
  rw [hs, card_insert_of_notMem]
  simp only [mem_filter, mem_univ, true_and]
  exact T.asymm _ _ h

theorem flip_outDeg_other (T : Tournament n) (u x : Fin n) (h : T.arc u x) (w : Fin n)
    (hu : w ≠ u) (hx : w ≠ x) : outDeg (T.flip u x h) w = outDeg T w := by
  unfold outDeg
  congr 1
  ext y
  rw [mem_filter, mem_filter]
  change (y ∈ univ ∧ ((w = x ∧ y = u) ∨ (T.arc w y ∧ ¬ (w = u ∧ y = x)))) ↔ (y ∈ univ ∧ T.arc w y)
  constructor
  · rintro ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact absurd h1 hx
    · exact ⟨mem_univ _, h1⟩
  · rintro ⟨-, h1⟩
    exact ⟨mem_univ _, Or.inr ⟨h1, fun h3 => hu h3.1⟩⟩

/-- Total discrepancy from the target `d`. -/
noncomputable def disc (d : Fin n → ℕ) (T : Tournament n) : ℕ :=
  ∑ v, Int.natAbs ((outDeg T v : ℤ) - d v)

theorem sum_two_points (f : Fin n → ℕ) (u x : Fin n) (hne : u ≠ x) :
    ∑ v, f v = f u + f x + ∑ v ∈ (univ.erase u).erase x, f v := by
  rw [← Finset.add_sum_erase univ f (mem_univ u),
    ← Finset.add_sum_erase (univ.erase u) f (by simp [hne.symm] : x ∈ univ.erase u)]
  ring

theorem disc_flip (d : Fin n → ℕ) (T : Tournament n) (u x : Fin n) (h : T.arc u x) :
    disc d (T.flip u x h) + Int.natAbs ((outDeg T u : ℤ) - d u) + Int.natAbs ((outDeg T x : ℤ) - d x)
      = disc d T + Int.natAbs ((outDeg T u : ℤ) - 1 - d u) + Int.natAbs ((outDeg T x : ℤ) + 1 - d x) := by
  have hne := arc_ne T h
  unfold disc
  rw [sum_two_points _ u x hne, sum_two_points (fun v => Int.natAbs ((outDeg T v : ℤ) - d v)) u x hne]
  have hrest : ∑ v ∈ (univ.erase u).erase x, Int.natAbs ((outDeg (T.flip u x h) v : ℤ) - d v)
      = ∑ v ∈ (univ.erase u).erase x, Int.natAbs ((outDeg T v : ℤ) - d v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [mem_erase, mem_univ, and_true] at hv
    rw [flip_outDeg_other T u x h v hv.2 hv.1]
  have h1 : (outDeg (T.flip u x h) u : ℤ) = outDeg T u - 1 := by
    have := flip_outDeg_u T u x h
    omega
  have h2 : (outDeg (T.flip u x h) x : ℤ) = outDeg T x + 1 := by
    have := flip_outDeg_x T u x h
    omega
  rw [hrest, h1, h2]
  ring

/-- A walk from an excess vertex to a deficient vertex allows the discrepancy to drop. -/
theorem walk_improves (d : Fin n → ℕ) (m : ℕ) :
    ∀ (T : Tournament n) (p : ℕ → Fin n), (∀ i, i < m → T.arc (p i) (p (i + 1))) →
      d (p 0) < outDeg T (p 0) → outDeg T (p m) < d (p m) →
      ∃ T' : Tournament n, disc d T' < disc d T := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T p hp hex hdef
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    -- an inner excess vertex
    by_cases ha : ∃ i, 0 < i ∧ i < m ∧ d (p i) < outDeg T (p i)
    · obtain ⟨i, hi0, him, hi⟩ := ha
      refine ih (m - i) (by omega) T (fun j => p (j + i)) ?_ ?_ ?_
      · intro j hj
        have := hp (j + i) (by omega)
        rwa [show j + i + 1 = j + 1 + i by omega] at this
      · simpa using hi
      · have : m - i + i = m := by omega
        simpa [this] using hdef
    -- an inner deficient vertex
    by_cases hb : ∃ i, 0 < i ∧ i < m ∧ outDeg T (p i) < d (p i)
    · obtain ⟨i, hi0, him, hi⟩ := hb
      exact ih i him T p (fun j hj => hp j (by omega)) hex hi
    -- the walk returns to its start
    by_cases hc : ∃ i, 0 < i ∧ i ≤ m ∧ p i = p 0
    · obtain ⟨i, hi0, him, hi⟩ := hc
      refine ih (m - i) (by omega) T (fun j => p (j + i)) ?_ ?_ ?_
      · intro j hj
        have := hp (j + i) (by omega)
        rwa [show j + i + 1 = j + 1 + i by omega] at this
      · simpa [hi] using hex
      · have : m - i + i = m := by omega
        simpa [this] using hdef
    push Not at ha hb hc
    have harc : T.arc (p 0) (p 1) := hp 0 hm
    have hflip := disc_flip d T (p 0) (p 1) harc
    rcases Nat.lt_or_ge 1 m with hm2 | hm1
    · -- `p 1` is exact
      have hex1 : outDeg T (p 1) = d (p 1) :=
        le_antisymm (ha 1 Nat.one_pos hm2) (hb 1 Nat.one_pos hm2)
      have hdisc : disc d (T.flip (p 0) (p 1) harc) = disc d T := by
        rw [hex1] at hflip
        have e1 : Int.natAbs ((d (p 1) : ℤ) + 1 - d (p 1)) = 1 := by
          rw [show (d (p 1) : ℤ) + 1 - d (p 1) = 1 by ring]; rfl
        have e2 : Int.natAbs ((d (p 1) : ℤ) - d (p 1)) = 0 := by simp
        rw [e1, e2] at hflip
        omega
      have hpm0 : p m ≠ p 0 := hc m hm le_rfl
      have hpm1 : p m ≠ p 1 := by
        intro h
        rw [h] at hdef
        omega
      have g1 : ∀ j, j < m - 1 →
          (T.flip (p 0) (p 1) harc).arc (p (j + 1)) (p (j + 1 + 1)) := by
        intro j hj
        have h1 := hp (j + 1) (by omega)
        refine Or.inr ⟨h1, fun h3 => ?_⟩
        exact hc (j + 1) (by omega) (by omega) h3.1
      have g2 : d (p (0 + 1)) < outDeg (T.flip (p 0) (p 1) harc) (p (0 + 1)) := by
        rw [Nat.zero_add, flip_outDeg_x, hex1]
        omega
      have g3 : outDeg (T.flip (p 0) (p 1) harc) (p (m - 1 + 1)) < d (p (m - 1 + 1)) := by
        rw [Nat.sub_add_cancel hm, flip_outDeg_other T _ _ harc _ hpm0 hpm1]
        exact hdef
      obtain ⟨T', hT'⟩ := ih (m - 1) (by omega) (T.flip (p 0) (p 1) harc) (fun j => p (j + 1))
        g1 g2 g3
      exact ⟨T', by omega⟩
    · have hm' : m = 1 := by omega
      subst hm'
      refine ⟨T.flip (p 0) (p 1) harc, ?_⟩
      omega

theorem exists_improve (d : Fin n → ℕ)
    (hd : ∀ A : Finset (Fin n), A.card.choose 2 ≤ ∑ v ∈ A, d v)
    (hsum : ∑ v, d v = n.choose 2) (T : Tournament n) (hT : 0 < disc d T) :
    ∃ T' : Tournament n, disc d T' < disc d T := by
  -- an excess vertex
  have hu : ∃ u, d u < outDeg T u := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ v ∈ (univ : Finset (Fin n)), outDeg T v = d v := by
      have := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := outDeg T) (g := d)
        (fun v _ => hcon v)).mp (by rw [sum_outDeg_univ, hsum])
      exact this
    have : disc d T = 0 := by
      unfold disc
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [hall v hv]
      simp
    omega
  obtain ⟨u, hu⟩ := hu
  set R : Finset (Fin n) := univ.filter (fun v => ∃ (m : ℕ) (p : ℕ → Fin n),
    p 0 = u ∧ p m = v ∧ ∀ i, i < m → T.arc (p i) (p (i + 1))) with hR
  have huR : u ∈ R := by
    rw [hR, mem_filter]
    exact ⟨mem_univ _, 0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hclosed : ∀ v ∈ R, ∀ w, T.arc v w → w ∈ R := by
    intro v hv w hvw
    rw [hR, mem_filter] at hv ⊢
    obtain ⟨-, m, p, hp0, hpm, hp⟩ := hv
    refine ⟨mem_univ _, m + 1, fun i => if i ≤ m then p i else w, ?_, ?_, ?_⟩
    · simp [hp0]
    · simp
    · intro i hi
      by_cases him : i + 1 ≤ m
      · have : i ≤ m := by omega
        simp only [him, this, if_true]
        exact hp i (by omega)
      · have h1 : i = m := by omega
        subst h1
        simp only [le_refl, if_true, him, if_false]
        rw [hpm]
        exact hvw
  have harcs : arcsFrom T R Rᶜ = 0 := by
    rw [arcsFrom_eq]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hvw
    exact (Finset.mem_compl.mp hw) (hclosed v hv w hvw)
  have hRsum : ∑ v ∈ R, outDeg T v = R.card.choose 2 := by
    rw [sum_outDeg, harcs, Nat.add_zero]
  have hv : ∃ v ∈ R, outDeg T v < d v := by
    by_contra hcon
    push Not at hcon
    have : ∑ v ∈ R, d v < ∑ v ∈ R, outDeg T v :=
      Finset.sum_lt_sum hcon ⟨u, huR, hu⟩
    have := hd R
    omega
  obtain ⟨v, hvR, hv⟩ := hv
  rw [hR, mem_filter] at hvR
  obtain ⟨-, m, p, hp0, hpm, hp⟩ := hvR
  exact walk_improves d m T p hp (by rw [hp0]; exact hu) (by rw [hpm]; exact hv)

/-- The transitive tournament. -/
def transTournament (n : ℕ) : Tournament n where
  arc a b := a < b
  irrefl := fun a h => lt_irrefl a h
  asymm := fun _ _ h1 h2 => lt_asymm h1 h2
  total := fun _ _ h => lt_or_gt_of_ne h

/-- **Landau's theorem** (subset form). -/
theorem landau (d : Fin n → ℕ)
    (hd : ∀ A : Finset (Fin n), A.card.choose 2 ≤ ∑ v ∈ A, d v)
    (hsum : ∑ v, d v = n.choose 2) :
    ∃ T : Tournament n, ∀ v, outDeg T v = d v := by
  have key : ∀ N : ℕ, ∀ T : Tournament n, disc d T = N → ∃ T' : Tournament n, disc d T' = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro T hT
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨T, hT⟩
      · obtain ⟨T', hT'⟩ := exists_improve d hd hsum T (by omega)
        exact ih (disc d T') (by omega) T' rfl
  obtain ⟨T, hT⟩ := key _ (transTournament n) rfl
  refine ⟨T, fun v => ?_⟩
  unfold disc at hT
  have := (Finset.sum_eq_zero_iff.mp hT) v (mem_univ v)
  omega

end TournamentPartition
