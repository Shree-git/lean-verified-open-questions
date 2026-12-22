import Lemmas.Reduction
import Lemmas.Layers

/-!
# The block structure of a counterexample

For centred scores `z` on `2k + 1` vertices such that every `k`-set has a score sum of absolute
value at least `(k - D) / 2`, with `0 ≤ D` and `2 D < k`: after possibly negating `z` there are
a low block `L` and a high block `J` with `|L| = |J| + 2 s + 1` such that every set of size `k`
or `k + 1` containing `s` more low than high vertices has score sum at least `(k - D) / 2`.
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hypotheses on the centred scores of a counterexample. -/
structure Cex (k : ℕ) (D : ℤ) (z : ι → ℤ) : Prop where
  card : Fintype.card ι = 2 * k + 1
  sum : ∑ v, z v = 0
  lo : ∀ A : Finset ι, (A.card.choose 2 : ℤ) ≤ ∑ v ∈ A, ((k : ℤ) + z v)
  hi : ∀ A : Finset ι, (A.card.choose 2 : ℤ) ≤ ∑ v ∈ A, ((k : ℤ) - z v)
  cex : ∀ X : Finset ι, X.card = k → (k : ℤ) - D ≤ 2 * |∑ v ∈ X, z v|

theorem Cex.neg {k : ℕ} {D : ℤ} {z : ι → ℤ} (h : Cex k D z) : Cex k D (fun v => - z v) where
  card := h.card
  sum := by rw [sum_neg_distrib, h.sum, neg_zero]
  lo := fun A => by simpa [sub_eq_add_neg] using h.hi A
  hi := fun A => by simpa [sub_eq_add_neg] using h.lo A
  cex := fun X hX => by rw [sum_neg_distrib, abs_neg]; exact h.cex X hX

theorem Cex.ge {k : ℕ} {D : ℤ} {z : ι → ℤ} (h : Cex k D z) (v : ι) : -(k : ℤ) ≤ z v := by
  have := h.lo {v}
  simp only [card_singleton, sum_singleton] at this
  have h0 : ((Nat.choose 1 2 : ℕ) : ℤ) = 0 := by norm_num
  linarith

theorem Cex.le {k : ℕ} {D : ℤ} {z : ι → ℤ} (h : Cex k D z) (v : ι) : z v ≤ k := by
  have := h.neg.ge v
  linarith

/-- The block structure. -/
def Blocks (k : ℕ) (D : ℤ) (z : ι → ℤ) : Prop :=
  ∃ (L J : Finset ι) (s : ℕ), Disjoint L J ∧ L.card = J.card + 2 * s + 1 ∧
    (∀ l ∈ L, z l ≤ D - k) ∧ (∀ j ∈ J, (k : ℤ) - D ≤ z j) ∧
    (∀ x, x ∉ L → x ∉ J → -D ≤ z x) ∧ (J.Nonempty → ∀ x, x ∉ L → x ∉ J → z x ≤ D) ∧
    ∀ X : Finset ι, (X.card = k ∨ X.card = k + 1) → (X ∩ L).card = (X ∩ J).card + s →
      (k : ℤ) - D ≤ 2 * ∑ v ∈ X, z v

/-- Blocks prepared for the sign argument. -/
structure Prep (k : ℕ) (D : ℤ) (z : ι → ℤ) (L J : Finset ι) : Prop where
  low : ∀ l ∈ L, z l ≤ D - k
  high : ∀ j ∈ J, (k : ℤ) - D ≤ z j
  chain : ∀ x, x ∉ L → x ∉ J →
    ∃ y y', |z y - z x| < k - D ∧ |z y' - z y| < k - D ∧ |z y'| < k - D
  sepL : ∀ l ∈ L, ∀ x, x ∉ L → x ∉ J → (k : ℤ) - D ≤ z x - z l
  sepJ : ∀ j ∈ J, ∀ x, x ∉ L → x ∉ J → (k : ℤ) - D ≤ z j - z x

theorem Prep.neg {k : ℕ} {D : ℤ} {z : ι → ℤ} {L J : Finset ι} (h : Prep k D z L J) :
    Prep k D (fun v => - z v) J L where
  low := fun j hj => by have := h.high j hj; linarith
  high := fun l hl => by have := h.low l hl; linarith
  chain := fun x hx hx' => by
    obtain ⟨y, y', h1, h2, h3⟩ := h.chain x hx' hx
    refine ⟨y, y', ?_, ?_, ?_⟩
    · rw [show - z y - - z x = -(z y - z x) by ring, abs_neg]; exact h1
    · rw [show - z y' - - z y = -(z y' - z y) by ring, abs_neg]; exact h2
    · rw [abs_neg]; exact h3
  sepL := fun j hj x hx hx' => by have := h.sepJ j hj x hx' hx; linarith
  sepJ := fun l hl x hx hx' => by have := h.sepL l hl x hx' hx; linarith

theorem prep_exists {k : ℕ} {D : ℤ} {z : ι → ℤ} (hD0 : 0 ≤ D) (hkD : 2 * D < k)
    (h : Cex k D z) : ∃ L J : Finset ι, Prep k D z L J := by
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset ι, L0 = univ.filter (fun v => z v ≤ D - k) := ⟨_, rfl⟩
  obtain ⟨J0, hJ0⟩ : ∃ J0 : Finset ι, J0 = univ.filter (fun v => (k : ℤ) - D ≤ z v) := ⟨_, rfl⟩
  have mL : ∀ v, v ∈ L0 ↔ z v ≤ D - k := fun v => by rw [hL0]; simp
  have mJ : ∀ v, v ∈ J0 ↔ (k : ℤ) - D ≤ z v := fun v => by rw [hJ0]; simp
  obtain ⟨sL, hsL⟩ : ∃ sL : Prop, sL = ∀ l ∈ L0, ∀ x, x ∉ L0 → x ∉ J0 → (k : ℤ) - D ≤ z x - z l :=
    ⟨_, rfl⟩
  obtain ⟨sJ, hsJ⟩ : ∃ sJ : Prop, sJ = ∀ j ∈ J0, ∀ x, x ∉ L0 → x ∉ J0 → (k : ℤ) - D ≤ z j - z x :=
    ⟨_, rfl⟩
  have f1 : ∀ l, l ∈ (if sL then L0 else ∅) → l ∈ L0 ∧ sL := by
    intro l hl
    by_cases hs : sL
    · rw [if_pos hs] at hl; exact ⟨hl, hs⟩
    · rw [if_neg hs] at hl; simp at hl
  have f2 : ∀ x, x ∉ (if sL then L0 else ∅) → x ∉ L0 ∨ ¬ sL := by
    intro x hx
    by_cases hs : sL
    · rw [if_pos hs] at hx; exact Or.inl hx
    · exact Or.inr hs
  have g1 : ∀ l, l ∈ (if sJ then J0 else ∅) → l ∈ J0 ∧ sJ := by
    intro l hl
    by_cases hs : sJ
    · rw [if_pos hs] at hl; exact ⟨hl, hs⟩
    · rw [if_neg hs] at hl; simp at hl
  have g2 : ∀ x, x ∉ (if sJ then J0 else ∅) → x ∉ J0 ∨ ¬ sJ := by
    intro x hx
    by_cases hs : sJ
    · rw [if_pos hs] at hx; exact Or.inl hx
    · exact Or.inr hs
  refine ⟨if sL then L0 else ∅, if sJ then J0 else ∅, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun l hl => (mL l).mp (f1 l hl).1
  · exact fun j hj => (mJ j).mp (g1 j hj).1
  · intro x hx hx'
    by_cases hxL : x ∈ L0
    · have hns : ¬ sL := (f2 x hx).resolve_left (fun h => h hxL)
      rw [hsL] at hns
      push Not at hns
      obtain ⟨l0, hl0, x0, hx0L, hx0J, hlt⟩ := hns
      rw [mL] at hxL hl0 hx0L
      rw [mJ] at hx0J
      have b1 := h.ge x
      have b2 := h.ge l0
      refine ⟨l0, x0, abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hxJ : x ∈ J0
      · have hns : ¬ sJ := (g2 x hx').resolve_left (fun h => h hxJ)
        rw [hsJ] at hns
        push Not at hns
        obtain ⟨j0, hj0, x0, hx0L, hx0J, hlt⟩ := hns
        rw [mJ] at hxJ hj0 hx0J
        rw [mL] at hx0L
        have b1 := h.le x
        have b2 := h.le j0
        refine ⟨j0, x0, abs_lt.mpr ⟨by linarith, by linarith⟩,
          abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · rw [mL] at hxL
        rw [mJ] at hxJ
        refine ⟨x, x, ?_, ?_, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · rw [sub_self, abs_zero]; linarith
        · rw [sub_self, abs_zero]; linarith
  · intro l hl x hx hx'
    obtain ⟨hl0, hs⟩ := f1 l hl
    have hxL : x ∉ L0 := (f2 x hx).resolve_right (fun h => h hs)
    by_cases hxJ : x ∈ J0
    · rw [mJ] at hxJ
      rw [mL] at hl0
      linarith
    · rw [hsL] at hs
      exact hs l hl0 x hxL hxJ
  · intro j hj x hx hx'
    obtain ⟨hj0, hs⟩ := g1 j hj
    have hxJ : x ∉ J0 := (g2 x hx').resolve_right (fun h => h hs)
    by_cases hxL : x ∈ L0
    · rw [mL] at hxL
      rw [mJ] at hj0
      linarith
    · rw [hsJ] at hs
      exact hs j hj0 x hxL hxJ

/-- Weights on the vertices together with a dummy of weight zero. -/
def wOpt (z : ι → ℤ) : Option ι → ℤ := fun o => o.elim 0 z

theorem sum_insertNone_wOpt (z : ι → ℤ) (X : Finset ι) :
    ∑ o ∈ insertNone X, wOpt z o = ∑ v ∈ X, z v := by
  rw [sum_insertNone]
  simp [wOpt]

theorem sum_map_wOpt (z : ι → ℤ) (X : Finset ι) :
    ∑ o ∈ X.map Function.Embedding.some, wOpt z o = ∑ v ∈ X, z v := by
  rw [sum_map]
  rfl

theorem cnt_insertNone (P X : Finset ι) :
    cnt (P.map Function.Embedding.some) (insertNone X) = ((X ∩ P).card : ℤ) := by
  rw [← cnt_eq_card]
  unfold cnt
  rw [sum_insertNone]
  simp

theorem cnt_map (P X : Finset ι) :
    cnt (P.map Function.Embedding.some) (X.map Function.Embedding.some)
      = ((X ∩ P).card : ℤ) := by
  rw [← cnt_eq_card]
  unfold cnt
  rw [sum_map]
  simp

theorem option_cases (A : Finset (Option ι)) :
    ∃ X : Finset ι, A = insertNone X ∨ A = X.map Function.Embedding.some := by
  refine ⟨eraseNone A, ?_⟩
  by_cases h : none ∈ A
  · left
    rw [insertNone_eraseNone, insert_eq_of_mem h]
  · right
    rw [map_some_eraseNone, erase_eq_of_notMem h]

theorem block_card_le {k : ℕ} {D : ℤ} {z : ι → ℤ} (hD0 : 0 ≤ D) (h : Cex k D z) (L : Finset ι)
    (hL : ∀ l ∈ L, z l ≤ D - k) : (L.card : ℤ) ≤ 2 * D + 1 := by
  have h1 := h.lo L
  have h2 : ∑ v ∈ L, ((k : ℤ) + z v) ≤ ∑ _v ∈ L, D :=
    sum_le_sum fun v hv => by have := hL v hv; linarith
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 := two_mul_choose_two L.card
  by_contra hcon
  push Not at hcon
  have h4 : (0 : ℤ) ≤ L.card := by positivity
  nlinarith

theorem oriented_of_prep {k : ℕ} {D : ℤ} {z : ι → ℤ} (hD0 : 0 ≤ D) (hkD : 2 * D < k)
    (h : Cex k D z) {L J : Finset ι} (hp : Prep k D z L J) (hle : J.card ≤ L.card) :
    Blocks k D z := by
  have hB : (0 : ℤ) < k - D := by linarith
  have hLJ : Disjoint L J := disjoint_left.mpr fun v hv hv' => by
    have := hp.low v hv
    have := hp.high v hv'
    linarith
  have hgood : ∀ A : Finset (Option ι), A.card = k + 1 →
      (k : ℤ) - D ≤ 2 * |∑ e ∈ A, wOpt z e| := by
    intro A hA
    obtain ⟨X, rfl | rfl⟩ := option_cases A
    · rw [sum_insertNone_wOpt]
      rw [card_insertNone] at hA
      exact h.cex X (by omega)
    · rw [sum_map_wOpt]
      rw [card_map] at hA
      have hc : Xᶜ.card = k := by rw [card_compl, h.card, hA]; omega
      have := h.cex Xᶜ hc
      have hs := sum_add_sum_compl X z
      rw [h.sum] at hs
      have e : ∑ v ∈ Xᶜ, z v = - ∑ v ∈ X, z v := by linarith
      rw [e, abs_neg] at this
      exact this
  have hLc := block_card_le hD0 h L hp.low
  have hJc := block_card_le hD0 h.neg J (fun j hj => by have := hp.high j hj; linarith)
  -- a real middle vertex
  have hmid : ∃ x, x ∉ L ∧ x ∉ J := by
    by_contra hcon
    push Not at hcon
    have hu : L ∪ J = univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true]
      by_cases hx : x ∈ L
      · exact Or.inl hx
      · exact Or.inr (hcon x hx)
    have hc : (L ∪ J).card = 2 * k + 1 := by rw [hu, card_univ, h.card]
    rw [card_union_of_disjoint hLJ] at hc
    have : ((L.card + J.card : ℕ) : ℤ) = 2 * k + 1 := by rw [hc]; push_cast; ring
    push_cast at this
    linarith
  obtain ⟨x0, hx0L, hx0J⟩ := hmid
  have key := central_layers (E := Option ι) (w := wOpt z) (N := k + 1) (B := (k : ℤ) - D)
    (by rw [Fintype.card_option, h.card]; ring)
    (by rw [Fintype.sum_option]; simp only [wOpt, Option.elim]; rw [h.sum]; ring)
    hB hgood (L.map Function.Embedding.some) (J.map Function.Embedding.some)
    ((disjoint_map _).mpr hLJ) (by rw [card_map, card_map]; exact hle) none (by simp) (by simp)
    ?_ ?_ ?_ ⟨some x0, by simpa using hx0L, by simpa using hx0J, by simp⟩ ?_ ?_
  · obtain ⟨s, hs, hsign⟩ := key
    rw [card_map, card_map] at hs
    have hLne : L.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨l0, hl0⟩ := hLne
    refine ⟨L, J, s, hLJ, hs, hp.low, hp.high, ?_, ?_, ?_⟩
    · intro x hxL hxJ
      have := hp.sepL l0 hl0 x hxL hxJ
      have := h.ge l0
      linarith
    · rintro ⟨j0, hj0⟩ x hxL hxJ
      have := hp.sepJ j0 hj0 x hxL hxJ
      have := h.le j0
      linarith
    intro X hX hidx
    rcases hX with hX | hX
    · have := hsign (insertNone X) (by rw [card_insertNone, hX])
        (by rw [cnt_insertNone, cnt_insertNone]; exact_mod_cast hidx)
      rwa [sum_insertNone_wOpt] at this
    · have := hsign (X.map Function.Embedding.some) (by rw [card_map, hX])
        (by rw [cnt_map, cnt_map]; exact_mod_cast hidx)
      rwa [sum_map_wOpt] at this
  · intro x hx y hy
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
    obtain ⟨l', hl', rfl⟩ := mem_map.mp hy
    have := hp.low l hl
    have := hp.low l' hl'
    have := h.ge l
    have := h.ge l'
    exact abs_lt.mpr ⟨by simp only [Function.Embedding.some_apply, wOpt, Option.elim]; linarith,
      by simp only [Function.Embedding.some_apply, wOpt, Option.elim]; linarith⟩
  · intro x hx y hy
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
    obtain ⟨l', hl', rfl⟩ := mem_map.mp hy
    have := hp.high l hl
    have := hp.high l' hl'
    have := h.le l
    have := h.le l'
    exact abs_lt.mpr ⟨by simp only [Function.Embedding.some_apply, wOpt, Option.elim]; linarith,
      by simp only [Function.Embedding.some_apply, wOpt, Option.elim]; linarith⟩
  · intro o hoL hoJ
    cases o with
    | none => exact Relation.ReflTransGen.refl
    | some x =>
      have hxL : x ∉ L := fun hx => hoL (mem_map_of_mem _ hx)
      have hxJ : x ∉ J := fun hx => hoJ (mem_map_of_mem _ hx)
      obtain ⟨y, y', h1, h2, h3⟩ := hp.chain x hxL hxJ
      refine Relation.ReflTransGen.head (b := some y) h1 ?_
      refine Relation.ReflTransGen.head (b := some y') h2 ?_
      refine Relation.ReflTransGen.single ?_
      show |wOpt z none - wOpt z (some y')| < k - D
      simp only [wOpt, Option.elim]
      rw [zero_sub, abs_neg]
      exact h3
  · intro lo hlo o hoL hoJ
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hlo
    have hl1 := hp.low l hl
    cases o with
    | none =>
      show z l < 0
      linarith
    | some x =>
      have hxL : x ∉ L := fun hx => hoL (mem_map_of_mem _ hx)
      have hxJ : x ∉ J := fun hx => hoJ (mem_map_of_mem _ hx)
      have := hp.sepL l hl x hxL hxJ
      show z l < z x
      linarith
  · intro lo hlo jo hjo o hoL hoJ hne
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hlo
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hjo
    cases o with
    | none => exact absurd rfl hne
    | some x =>
      have hxL : x ∉ L := fun hx => hoL (mem_map_of_mem _ hx)
      have hxJ : x ∉ J := fun hx => hoJ (mem_map_of_mem _ hx)
      have s1 := hp.sepL l hl x hxL hxJ
      have s2 := hp.sepJ j hj x hxL hxJ
      have b1 := h.ge l
      have b2 := h.le j
      show |z l + z j - 0 - z x| < k - D
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **The block structure of a counterexample**, up to negation of the scores. -/
theorem core_blocks {k : ℕ} {D : ℤ} {z : ι → ℤ} (hD0 : 0 ≤ D) (hkD : 2 * D < k)
    (h : Cex k D z) : Blocks k D z ∨ Blocks k D (fun v => - z v) := by
  obtain ⟨L, J, hp⟩ := prep_exists hD0 hkD h
  rcases le_total J.card L.card with hle | hle
  · exact Or.inl (oriented_of_prep hD0 hkD h hp hle)
  · exact Or.inr (oriented_of_prep hD0 hkD h.neg hp.neg hle)

/-! ### Tournaments -/

theorem cex_of_tournament {k : ℕ} (T : Tournament (2 * k + 1)) (D : ℤ)
    (hcex : ∀ X : Finset (Fin (2 * k + 1)), X.card = k →
      (k : ℤ) - D ≤ 2 * |scoreSum T k X|) :
    Cex k D (fun v => (outDeg T v : ℤ) - k) where
  card := Fintype.card_fin _
  sum := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum,
      sum_outDeg_univ]
    have := two_mul_choose_two (2 * k + 1)
    push_cast at this ⊢
    linarith
  lo := fun A => by
    have := out_low T A
    simpa using this
  hi := fun A => by
    have := out_high T A
    refine this.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    push_cast
    ring
  cex := hcex

/-- Block structure (3) for the centred scores `z`. -/
def Core3 {n : ℕ} (z : Fin n → ℤ) (k : ℕ) (D : ℤ) : Prop :=
  ∃ (L J : Finset (Fin n)) (s : ℕ), Disjoint L J ∧ L.card = J.card + 2 * s + 1 ∧
    (∀ v ∈ L, z v + k ≤ D) ∧
    ∀ X : Finset (Fin n), X.card = k → (X ∩ L).card = s + (X ∩ J).card →
      (k : ℤ) - D ≤ 2 * ∑ v ∈ X, z v

theorem core3_of_blocks {n : ℕ} {z : Fin n → ℤ} {k : ℕ} {D : ℤ} (h : Blocks k D z) :
    Core3 z k D := by
  obtain ⟨L, J, s, h1, h2, h3, -, -, -, h5⟩ := h
  exact ⟨L, J, s, h1, h2, fun v hv => by have := h3 v hv; linarith,
    fun X hX hidx => h5 X (Or.inl hX) (by omega)⟩

/-- Gap lemma and sign lemma for tournaments. -/
theorem core3_interface {k : ℕ} (T : Tournament (2 * k + 1)) (D : ℤ) (hD0 : 0 ≤ D)
    (hkD : 2 * D < k)
    (hcex : ∀ X : Finset (Fin (2 * k + 1)), X.card = k → (k : ℤ) - D ≤ 2 * |scoreSum T k X|) :
    Core3 (fun v => (outDeg T v : ℤ) - k) k D ∨ Core3 (fun v => (k : ℤ) - outDeg T v) k D := by
  rcases core_blocks hD0 hkD (cex_of_tournament T D hcex) with h | h
  · exact Or.inl (core3_of_blocks h)
  · right
    have e : (fun v => (k : ℤ) - outDeg T v) = (fun v => -((outDeg T v : ℤ) - k)) := by
      funext v; ring
    rw [e]
    exact core3_of_blocks h

end TournamentPartition
