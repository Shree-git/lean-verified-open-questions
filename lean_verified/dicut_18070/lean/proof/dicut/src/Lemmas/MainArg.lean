import Lemmas.LemmaB
import Lemmas.EArith
import Lemmas.OrderStat
import Lemmas.Upper

/-!
# The main argument (Lemmas C, D, E and the conclusion)

Under the numeric hypotheses `NumHyp k D` (with `D = E(k) - 2`), the context of Lemma B is
contradictory.
-/

namespace TournamentPartition

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The inequalities (U) and (V) at `l = ln / ld`, with denominators cleared. -/
def UVProp (k D s b ln ld : ℤ) : Prop :=
  2 * k * (D + s * s + s) * ld - 2 * k * ln <
      2 * k * ld * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * ln + (k - (D + s * s + s)) * ld) ∧
  (s = 0 ∨ 2 * (k - 2 * s) * ((D + s * s + s) * ld - ln) <
      (k - 2 * b) * ((k - (D + s * s + s)) * ld + 2 * s * (k * ld - ln))
        - 2 * (k - 2 * s) * ld * (k - 2 * s - 2 * b) * (s - 1))

/-- The hypotheses used at one value of the index `s`. -/
def SecHyp (k D s : ℤ) : Prop :=
  D + (D + s * s + s) < k ∧ (s + 1) * k < (k - s) * (k - (D + s * s + s)) ∧
  ∀ b a L0 : ℤ, 0 ≤ b → a = b + 2 * s + 1 → 2 * s + b ≤ 2 * D → a * (a - 1) ≤ 2 * L0 →
    L0 ≤ a * D → (0 < s → a * (k - s) * (k - (D + s * s + s)) ≤ (a * k - L0) * (k - 2 * s * s - 2 * s)) →
    UVProp k D s b L0 a

/-- The numeric hypotheses for `k` and `D`. -/
def NumHyp (k D : ℤ) : Prop :=
  0 ≤ D ∧ 2 * D + 1 ≤ k ∧ 4 * D ≤ k ∧
  ((∃ h : ℕ, 1 ≤ h ∧ 2 * D + (h : ℤ) * h + h < k ∧ 4 * D + h ≤ k ∧
      (D + 1) * k < (k - D) * (k - (D + (h : ℤ) * h + h)) ∧
      ∀ s : ℤ, 0 ≤ s → s ≤ D → 2 * h * s ≤ D + (h : ℤ) * h → SecHyp k D s) ∨
    (∀ s : ℤ, 0 ≤ s → s ≤ D → SecHyp k D s))

/-! ### Arithmetic cores of Lemma E -/

theorem arithU (k s b a L0 Ds β τ : ℤ) (hk : 0 < k) (ha : 0 < a) (hp : 0 < k - 2 * s)
    (hpb : 0 ≤ k - 2 * s - 2 * b)
    (F0 : (k - 2 * s) * (k - 2 * b) * (s + 1) + 2 * b * β ≤ (k - 2 * s) * τ)
    (F1 : k * β ≤ (k - 2 * s) * τ)
    (Fi : a * (k - Ds) + 2 * s * (a * k - L0) ≤ 2 * a * β)
    (Fii : 2 * a * τ ≤ -(a * (k - Ds)) + 2 * (s + 1) * (a * k - L0))
    (U : 2 * k * Ds * a - 2 * k * L0 <
      2 * k * a * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * L0 + (k - Ds) * a)) :
    False := by
  have F3 : a * (τ - β) ≤ a * Ds - L0 := by linarith
  -- 2 a k β ≤ 2 a (k - 2 * s) τ ≤ (k - 2 * s) (…)
  have h1 : 2 * a * (k * β) ≤ 2 * a * ((k - 2 * s) * τ) := mul_le_mul_of_nonneg_left F1 (by positivity)
  have h2 : (k - 2 * s) * (2 * a * τ) ≤ (k - 2 * s) * (-(a * (k - Ds)) + 2 * (s + 1) * (a * k - L0)) :=
    mul_le_mul_of_nonneg_left Fii hp.le
  -- (k - 2 * s) Δ ≥ (k - 2 * s) (k - 2b)(s+1) - ((k - 2 * s) - 2b) β
  have h3 : 2 * a * k * ((k - 2 * s) * (k - 2 * b) * (s + 1) - ((k - 2 * s) - 2 * b) * β)
      ≤ 2 * a * k * ((k - 2 * s) * τ - (k - 2 * s) * β) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h4 : ((k - 2 * s) - 2 * b) * (2 * a * (k * β)) ≤ ((k - 2 * s) - 2 * b) * ((k - 2 * s) * (-(a * (k - Ds)) + 2 * (s + 1) * (a * k - L0))) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have h5 : (k - 2 * s) * (2 * k * (a * (τ - β))) ≤ (k - 2 * s) * (2 * k * (a * Ds - L0)) := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith
  have h6 : (k - 2 * s) * (2 * k * (a * Ds - L0)) <
      (k - 2 * s) * (2 * k * a * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * L0 + (k - Ds) * a)) := by
    apply mul_lt_mul_of_pos_left _ hp
    linarith
  nlinarith

theorem arithV (k s b a L0 Ds β τ : ℤ) (hk : 0 < k) (ha : 0 < a) (hp : 0 < k - 2 * s)
    (hkb : 0 ≤ k - 2 * b)
    (G0 : k * β ≤ k * (k - 2 * s - 2 * b) * (s - 1) + 2 * b * τ)
    (G1 : k * β ≤ (k - 2 * s) * τ)
    (Fi : a * (k - Ds) + 2 * s * (a * k - L0) ≤ 2 * a * β)
    (Fii : 2 * a * τ ≤ -(a * (k - Ds)) + 2 * (s + 1) * (a * k - L0))
    (V : 2 * (k - 2 * s) * (Ds * a - L0) <
      (k - 2 * b) * ((k - Ds) * a + 2 * s * (k * a - L0))
        - 2 * (k - 2 * s) * a * (k - 2 * s - 2 * b) * (s - 1)) :
    False := by
  have F3 : a * (τ - β) ≤ a * Ds - L0 := by linarith
  -- 2 a (k - 2 * s) τ ≥ 2 a k β ≥ k (a (k - Ds) + 2 s (a k - L0))
  have h1 : 2 * a * (k * β) ≤ 2 * a * ((k - 2 * s) * τ) := mul_le_mul_of_nonneg_left G1 (by positivity)
  have h2 : k * (a * (k - Ds) + 2 * s * (a * k - L0)) ≤ k * (2 * a * β) :=
    mul_le_mul_of_nonneg_left Fi hk.le
  -- k Δ ≥ (k - 2b) τ - k ((k - 2 * s) - 2b)(s - 1)
  have h3 : (k - 2 * b) * (k * (a * (k - Ds) + 2 * s * (a * k - L0))) ≤ (k - 2 * b) * (2 * a * ((k - 2 * s) * τ)) := by
    apply mul_le_mul_of_nonneg_left _ hkb
    linarith
  have h4 : 2 * a * (k - 2 * s) * (k * β) ≤ 2 * a * (k - 2 * s) * (k * (k - 2 * s - 2 * b) * (s - 1) + 2 * b * τ) :=
    mul_le_mul_of_nonneg_left G0 (by positivity)
  have h5 : 2 * (k - 2 * s) * k * (a * (τ - β)) ≤ 2 * (k - 2 * s) * k * (a * Ds - L0) :=
    mul_le_mul_of_nonneg_left F3 (by positivity)
  have h6 : k * (2 * (k - 2 * s) * (Ds * a - L0)) < k * ((k - 2 * b) * ((k - Ds) * a + 2 * s * (k * a - L0))
        - 2 * (k - 2 * s) * a * (k - 2 * s - 2 * b) * (s - 1)) := mul_lt_mul_of_pos_left V hk
  nlinarith

/-! ### Averages -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem avg_whole_le (A B : Finset ι) (f : ι → ℤ) (hAB : A ⊆ B)
    (hx : ∀ x ∈ A, ∀ y ∈ B, y ∉ A → f x ≤ f y) :
    (B.card : ℤ) * ∑ v ∈ A, f v ≤ (A.card : ℤ) * ∑ v ∈ B, f v := by
  have h1 := avg_le A B f hAB hx
  have h2 := sum_sdiff (f := f) hAB
  have h3 : ((B \ A).card : ℤ) = B.card - A.card := by
    rw [card_sdiff_of_subset hAB]; push_cast [card_le_card hAB]; ring
  rw [h3] at h1
  nlinarith

theorem avg_whole_ge (A B : Finset ι) (f : ι → ℤ) (hAB : A ⊆ B)
    (hx : ∀ x ∈ A, ∀ y ∈ B, y ∉ A → f y ≤ f x) :
    (A.card : ℤ) * ∑ v ∈ B, f v ≤ (B.card : ℤ) * ∑ v ∈ A, f v := by
  have := avg_whole_le A B (fun v => -f v) hAB (fun x hx' y hy hyA => by linarith [hx x hx' y hy hyA])
  simp only [sum_neg_distrib, mul_neg] at this
  linarith

/-- Mean of a bottom set is at most the mean of a top set. -/
theorem mean_cmp (B C C' : Finset ι) (f : ι → ℤ) (hC : C ⊆ B) (hC' : C' ⊆ B)
    (hx : ∀ x ∈ C, ∀ y ∈ B, y ∉ C → f x ≤ f y) (hx' : ∀ x ∈ C', ∀ y ∈ B, y ∉ C' → f y ≤ f x) :
    (C'.card : ℤ) * ∑ v ∈ C, f v ≤ (C.card : ℤ) * ∑ v ∈ C', f v := by
  have h1 := avg_whole_le C B f hC hx
  have h2 := avg_whole_ge C' B f hC' hx'
  rcases B.eq_empty_or_nonempty with hB | hB
  · have : C = ∅ := subset_empty.mp (hB ▸ hC)
    subst this; simp
  have hm : (0 : ℤ) < B.card := by exact_mod_cast card_pos.mpr hB
  have h3 : (C'.card : ℤ) * ((B.card : ℤ) * ∑ v ∈ C, f v) ≤ (C'.card : ℤ) * ((C.card : ℤ) * ∑ v ∈ B, f v) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (C.card : ℤ) * ((C'.card : ℤ) * ∑ v ∈ B, f v) ≤ (C.card : ℤ) * ((B.card : ℤ) * ∑ v ∈ C', f v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have : (B.card : ℤ) * ((C'.card : ℤ) * ∑ v ∈ C, f v) ≤ (B.card : ℤ) * ((C.card : ℤ) * ∑ v ∈ C', f v) := by
    nlinarith
  exact le_of_mul_le_mul_left this hm

namespace Ctx

variable {k : ℕ} {D : ℤ} {z : ι → ℤ} {L J : Finset ι} {s : ℕ}

theorem union_parts (c : Ctx k D z L J s) {A C : Finset ι} (hA : A ⊆ L) (hC : C ⊆ mids L J) :
    Disjoint A C ∧ (A ∪ C) ∩ L = A ∧ (A ∪ C) ∩ J = ∅ := by
  have hCL : ∀ v ∈ C, v ∉ L := fun v hv => (mem_mids.mp (hC hv)).1
  have hCJ : ∀ v ∈ C, v ∉ J := fun v hv => (mem_mids.mp (hC hv)).2
  refine ⟨disjoint_left.mpr fun v hv hv' => hCL v hv' (hA hv), ?_, ?_⟩
  · ext v
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hv | hv, hvL⟩
      · exact hv
      · exact absurd hvL (hCL v hv)
    · intro hv; exact ⟨Or.inl hv, hA hv⟩
  · ext v
    simp only [mem_inter, mem_union, notMem_empty, iff_false, not_and]
    rintro (hv | hv) hvJ
    · exact disjoint_left.mp c.disj (hA hv) hvJ
    · exact hCJ v hv hvJ

theorem useP (c : Ctx k D z L J s) (g : ℕ)
    (hP : ∀ X : Finset ι, (X.card + g = k ∨ X.card = k + 1 + g) →
      (X ∩ L).card = (X ∩ J).card + s → (k : ℤ) - Dl D g ≤ 2 * ∑ v ∈ X, z v)
    {A C : Finset ι} (hA : A ⊆ L) (hAc : A.card = s) (hC : C ⊆ mids L J)
    (hsz : A.card + C.card + g = k ∨ A.card + C.card = k + 1 + g) :
    (k : ℤ) - Dl D g ≤ 2 * (∑ v ∈ A, z v + ∑ v ∈ C, z v) := by
  obtain ⟨hd, h1, h2⟩ := c.union_parts hA hC
  have := hP (A ∪ C) (by rw [card_union_of_disjoint hd]; exact hsz)
    (by rw [h1, h2, card_empty, hAc]; omega)
  rwa [sum_union hd] at this

theorem useQ (c : Ctx k D z L J s) (g : ℕ)
    (hP : ∀ X : Finset ι, (X.card + g = k ∨ X.card = k + 1 + g) →
      (X ∩ L).card = (X ∩ J).card + s → (k : ℤ) - Dl D g ≤ 2 * ∑ v ∈ X, z v)
    {A C : Finset ι} (hA : A ⊆ L) (hAc : A.card = s + 1) (hC : C ⊆ mids L J)
    (hsz : A.card + C.card + g = k ∨ A.card + C.card = k + 1 + g) :
    2 * (∑ v ∈ A, z v + ∑ v ∈ C, z v) ≤ -((k : ℤ) - Dl D g) := by
  obtain ⟨hd, h1, h2⟩ := c.union_parts hA hC
  have := c.upper_of_lower g hP (A ∪ C) (by rw [card_union_of_disjoint hd]; exact hsz)
    (by rw [h1, h2, card_empty, hAc]; omega)
  rwa [sum_union hd] at this

theorem mids_card (c : Ctx k D z L J s) : (mids L J).card + 2 * J.card + 2 * s = 2 * k := by
  have := card_mids (k := k) L J c.disj c.cex.card
  have := c.card
  omega

/-- Lemma C, intermediate inequality: with `Z = Σ_L z`,
`a (k - s)(k - D_h) ≤ (-Z)(k - s - h(2s+1))`. -/
theorem lemmaC (c : Ctx k D z L J s) (h : ℕ)
    (hP : ∀ X : Finset ι, (X.card + h = k ∨ X.card = k + 1 + h) →
      (X ∩ L).card = (X ∩ J).card + s → (k : ℤ) - Dl D h ≤ 2 * ∑ v ∈ X, z v)
    (hk : s + 2 * J.card + h ≤ k) :
    (L.card : ℤ) * ((k : ℤ) - s) * ((k : ℤ) - Dl D h) ≤
      (-∑ v ∈ L, z v) * ((k : ℤ) - s - h * (2 * s + 1)) := by
  have hm := c.mids_card
  have hcard := c.card
  obtain ⟨A, hAL, hAc, -, hAx⟩ := exists_min_subset L z s (by omega)
  obtain ⟨A', hA'L, hA'c, -, hA'x⟩ := exists_max_subset L z (s + 1) (by omega)
  obtain ⟨C, hCM, hCc, -, hCx⟩ := exists_min_subset (mids L J) z (k - s - h) (by omega)
  obtain ⟨C', hC'M, hC'c, -, hC'x⟩ := exists_max_subset (mids L J) z (k - s + h) (by omega)
  have i1 := c.useP h hP hAL hAc hCM (by omega)
  have i2 := c.useQ h hP hA'L hA'c hC'M (by omega)
  have a1 := avg_whole_le A L z hAL hAx
  have a2 := avg_whole_ge A' L z hA'L hA'x
  have mc := mean_cmp (mids L J) C C' z hCM hC'M hCx hC'x
  rw [hAc] at a1
  rw [hA'c] at a2
  rw [hCc, hC'c] at mc
  have e1 : ((k - s - h : ℕ) : ℤ) = (k : ℤ) - s - h := by omega
  have e2 : ((k - s + h : ℕ) : ℤ) = (k : ℤ) - s + h := by omega
  rw [e1, e2] at mc
  set a : ℤ := (L.card : ℤ)
  set Z := ∑ v ∈ L, z v
  set ν := (k : ℤ) - Dl D h
  have ha : (0 : ℤ) ≤ a := by positivity
  have hc0 : (0 : ℤ) ≤ (k : ℤ) - s - h := by omega
  have hc1 : (0 : ℤ) ≤ (k : ℤ) - s + h := by omega
  have e3 : a * ν - 2 * s * Z ≤ a * (2 * ∑ v ∈ C, z v) := by nlinarith
  have e4 : a * (2 * ∑ v ∈ C', z v) ≤ -(a * ν) - 2 * ((s : ℤ) + 1) * Z := by push_cast at a2; nlinarith
  have k1 := mul_le_mul_of_nonneg_left e3 hc1
  have k2 := mul_le_mul_of_nonneg_left e4 hc0
  have k3 := mul_le_mul_of_nonneg_left mc (show (0 : ℤ) ≤ 2 * a by positivity)
  nlinarith

end Ctx

end TournamentPartition
