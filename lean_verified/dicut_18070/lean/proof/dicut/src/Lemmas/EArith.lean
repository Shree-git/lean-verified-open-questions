import Lemmas.Defs
import Lemmas.LemmaB

/-!
# Arithmetic of `E(k)`

`sterm k s` is the least cost at a fixed `s`; `Ecb k B` is the minimum over `s < B` together
with the value `k` of `(s, t) = (0, k)`. If `k < B * B` then `E k = Ecb k B`.
-/

namespace TournamentPartition

/-- The cost of a pair `(s, t)`. -/
def cost (k s t : ℕ) : ℕ := s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t)

/-- Least cost at a fixed `s` (meaningful for `s ≤ k`). -/
def sterm (k s : ℕ) : ℕ :=
  s * s + (k - s) / (2 * s + 1) + min ((k - s) % (2 * s + 1)) (2 * s + 2 - (k - s) % (2 * s + 1))

/-- Minimum of `sterm k s` over `s < B`, and `k`. -/
def Ecb (k B : ℕ) : ℕ := ((List.range B).map (sterm k)).foldr min k

theorem E_le_cost (k s t : ℕ) : E k ≤ cost k s t :=
  Nat.sInf_le ⟨s, t, rfl⟩

theorem E_mem (k : ℕ) : ∃ s t : ℕ, E k = cost k s t :=
  Nat.sInf_mem (s := {e : ℕ | ∃ s t : ℕ, e = s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t)})
    ⟨_, 0, 0, rfl⟩

theorem le_E (k c : ℕ) (h : ∀ s t, c ≤ cost k s t) : c ≤ E k := by
  obtain ⟨s, t, hst⟩ := E_mem k
  rw [hst]; exact h s t

theorem cost_zero_k (k : ℕ) : cost k 0 k = k := by
  unfold cost; simp

/-- `sterm` is a lower bound for the costs at `s` (for `s ≤ k`). -/
theorem sterm_le_cost (k s t : ℕ) (hs : s ≤ k) : sterm k s ≤ cost k s t := by
  unfold sterm cost
  set q := (k - s) / (2 * s + 1)
  set r := (k - s) % (2 * s + 1)
  have hdiv : (2 * s + 1) * q + r = k - s := Nat.div_add_mod _ _
  have hr : r < 2 * s + 1 := Nat.mod_lt _ (by omega)
  have hkz : ((k : ℤ) - s) = (2 * s + 1) * q + r := by
    have : (((2 * s + 1) * q + r : ℕ) : ℤ) = ((k - s : ℕ) : ℤ) := by rw [hdiv]
    push_cast at this; omega
  have e1 : (k : ℤ) - 2 * s * t - s - t = (2 * s + 1) * ((q : ℤ) - t) + r := by
    linear_combination hkz
  rw [e1]
  rcases le_or_gt t q with h | h
  · have hnn : 0 ≤ (2 * s + 1 : ℤ) * ((q : ℤ) - t) + r := by
      have : (0 : ℤ) ≤ (q : ℤ) - t := by omega
      positivity
    have h2 : (0 : ℤ) ≤ (s : ℤ) * ((q : ℤ) - t) := by
      have : (0 : ℤ) ≤ (q : ℤ) - t := by omega
      positivity
    have : ((s * s + q + min r (2 * s + 2 - r) : ℕ) : ℤ) ≤
        ((s ^ 2 + t + Int.natAbs ((2 * s + 1 : ℤ) * ((q : ℤ) - t) + r) : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hnn]
      have hm : min (r : ℤ) ((2 * s + 2 - r : ℕ) : ℤ) ≤ r := min_le_left _ _
      nlinarith
    exact_mod_cast this
  · have hnp : (2 * s + 1 : ℤ) * ((q : ℤ) - t) + r ≤ 0 := by
      have : (q : ℤ) - t ≤ -1 := by omega
      nlinarith
    have h2 : (0 : ℤ) ≤ ((t : ℤ) - q - 1) * (2 * s + 2) := by
      have : (0 : ℤ) ≤ (t : ℤ) - q - 1 := by omega
      positivity
    have hc : ((2 * s + 2 - r : ℕ) : ℤ) = 2 * s + 2 - r := by omega
    have : ((s * s + q + min r (2 * s + 2 - r) : ℕ) : ℤ) ≤
        ((s ^ 2 + t + Int.natAbs ((2 * s + 1 : ℤ) * ((q : ℤ) - t) + r) : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonpos hnp]
      rw [hc]
      have hm : min (r : ℤ) (2 * s + 2 - r) ≤ 2 * s + 2 - r := min_le_right _ _
      nlinarith
    exact_mod_cast this

/-- `sterm` is attained, with the normalised decomposition used by the construction. -/
theorem sterm_decomp (k s : ℕ) (hs : s ≤ k) : ∃ t e : ℕ, sterm k s = s ^ 2 + t + e ∧ e ≤ s ∧
    ((k = 2 * s * t + s + t + e) ∨ (k + e = 2 * s * t + s + t ∧ 1 ≤ t)) := by
  unfold sterm
  set q := (k - s) / (2 * s + 1)
  set r := (k - s) % (2 * s + 1)
  have hdiv : (2 * s + 1) * q + r = k - s := Nat.div_add_mod _ _
  have hr : r < 2 * s + 1 := Nat.mod_lt _ (by omega)
  rcases le_or_gt r s with h | h
  · refine ⟨q, r, ?_, h, Or.inl ?_⟩
    · rw [min_eq_left (by omega)]; ring
    · have : (2 * s + 1) * q = 2 * s * q + q := by ring
      omega
  · refine ⟨q + 1, 2 * s + 1 - r, ?_, by omega, Or.inr ⟨?_, Nat.le_add_left 1 q⟩⟩
    · have h' : 2 * s + 2 - r ≤ r := by omega
      rw [min_eq_right h']
      have : 2 * s + 2 - r = (2 * s + 1 - r) + 1 := by omega
      rw [this]; ring
    · have : (2 * s + 1) * q = 2 * s * q + q := by ring
      have : 2 * s * (q + 1) = 2 * s * q + 2 * s := by ring
      omega

theorem sterm_cost (k s : ℕ) (hs : s ≤ k) : ∃ t, cost k s t = sterm k s := by
  obtain ⟨t, e, h1, -, h3⟩ := sterm_decomp k s hs
  refine ⟨t, ?_⟩
  unfold cost
  rw [h1]
  rcases h3 with h | ⟨h, -⟩
  · have : (k : ℤ) - 2 * s * t - s - t = e := by
      have : (k : ℤ) = 2 * s * t + s + t + e := by exact_mod_cast h
      linarith
    rw [this]; simp
  · have : (k : ℤ) - 2 * s * t - s - t = -e := by
      have : (k : ℤ) + e = 2 * s * t + s + t := by exact_mod_cast h
      linarith
    rw [this]; simp

theorem foldr_min_le_init (l : List ℕ) (a : ℕ) : l.foldr min a ≤ a := by
  induction l with
  | nil => exact le_refl _
  | cons x l ih => exact (min_le_right _ _).trans ih

theorem foldr_min_le_mem (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : l.foldr min a ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

theorem foldr_min_cases (l : List ℕ) (a : ℕ) : l.foldr min a = a ∨ l.foldr min a ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total y (l.foldr min a) with h | h
    · rw [min_eq_left h]; exact Or.inr (Or.inl rfl)
    · rw [min_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

theorem cost_ge_sq (k s t : ℕ) : s ^ 2 ≤ cost k s t := by
  unfold cost; omega

/-- `E k = Ecb k B` whenever `k < B * B`. -/
theorem E_eq_Ecb (k B : ℕ) (hB : k < B * B) : E k = Ecb k B := by
  apply le_antisymm
  · unfold Ecb
    rcases foldr_min_cases ((List.range B).map (sterm k)) k with h | h
    · rw [h]; exact (E_le_cost k 0 k).trans (le_of_eq (cost_zero_k k))
    · obtain ⟨s, hs, hv⟩ := List.mem_map.mp h
      rw [← hv]
      rcases le_or_gt s k with hsk | hsk
      · obtain ⟨t, ht⟩ := sterm_cost k s hsk
        rw [← ht]; exact E_le_cost k s t
      · -- s > k: sterm ≥ s*s ≥ ... but the fold value is ≤ k anyway
        have h1 := foldr_min_le_init ((List.range B).map (sterm k)) k
        rw [← hv] at h1
        have : k ≤ s * s := by nlinarith
        have hss : s * s ≤ sterm k s := by
          unfold sterm; rw [Nat.add_assoc]; exact Nat.le_add_right _ _
        have : k ≤ sterm k s := le_trans this hss
        have h2 : sterm k s = k := le_antisymm (by rw [hv]; exact foldr_min_le_init _ _) this
        rw [h2]; exact (E_le_cost k 0 k).trans (le_of_eq (cost_zero_k k))
  · apply le_E
    intro s t
    rcases le_or_gt B s with hs | hs
    · have h1 : k < s ^ 2 := by nlinarith
      have h2 := cost_ge_sq k s t
      have h3 := foldr_min_le_init ((List.range B).map (sterm k)) k
      unfold Ecb; omega
    · rcases le_or_gt s k with hsk | hsk
      · refine le_trans ?_ (sterm_le_cost k s t hsk)
        exact foldr_min_le_mem _ _ _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
      · have h2 := cost_ge_sq k s t
        have h3 := foldr_min_le_init ((List.range B).map (sterm k)) k
        have : k ≤ s ^ 2 := by nlinarith
        unfold Ecb; omega

/-- A normalised minimiser of `E`. -/
theorem E_decomp (k : ℕ) : ∃ s t e : ℕ, E k = s ^ 2 + t + e ∧ e ≤ s ∧ s ≤ k ∧
    ((k = 2 * s * t + s + t + e) ∨ (k + e = 2 * s * t + s + t ∧ 1 ≤ t)) := by
  rw [E_eq_Ecb k (k + 1) (by nlinarith)]
  unfold Ecb
  rcases foldr_min_cases ((List.range (k + 1)).map (sterm k)) k with h | h
  · rw [h]; exact ⟨0, k, 0, by ring, le_refl _, Nat.zero_le _, Or.inl (by ring)⟩
  · obtain ⟨s, hs, hv⟩ := List.mem_map.mp h
    have hsk : s ≤ k := by have := List.mem_range.mp hs; omega
    obtain ⟨t, e, h1, h2, h3⟩ := sterm_decomp k s hsk
    exact ⟨s, t, e, by rw [← hv, h1], h2, hsk, h3⟩

/-- `E k ≡ k (mod 2)`. -/
theorem E_parity (k : ℕ) : Even (k + E k) := by
  obtain ⟨s, t, hst⟩ := E_mem k
  rw [hst]
  unfold cost
  apply (Int.even_coe_nat _).mp
  push_cast
  rcases Int.natAbs_eq ((k : ℤ) - 2 * s * t - s - t) with h | h
  · have h' : (Int.natAbs ((k : ℤ) - 2 * s * t - s - t) : ℤ) = (k : ℤ) - 2 * s * t - s - t := by
      omega
    have : (k : ℤ) + ((s : ℤ) ^ 2 + t + |(k : ℤ) - 2 * s * t - s - t|)
        = 2 * ((k : ℤ) - s * t) + (s : ℤ) * (s - 1) := by
      rw [← Int.natCast_natAbs, h']; ring
    rw [this]
    exact (even_two_mul _).add (Int.even_mul_pred_self _)
  · have h' : (Int.natAbs ((k : ℤ) - 2 * s * t - s - t) : ℤ) = -((k : ℤ) - 2 * s * t - s - t) := by
      omega
    have : (k : ℤ) + ((s : ℤ) ^ 2 + t + |(k : ℤ) - 2 * s * t - s - t|)
        = 2 * ((t : ℤ) + s * t) + (s : ℤ) * (s + 1) := by
      rw [← Int.natCast_natAbs, h']; ring
    rw [this]
    exact (even_two_mul _).add (Int.even_mul_succ_self _)

theorem E_ge_two (k : ℕ) (hk : 2 ≤ k) : 2 ≤ E k := by
  apply le_E
  intro s t
  unfold cost
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s <;> simp <;> omega
  · have : 4 ≤ s ^ 2 := by nlinarith
    omega

end TournamentPartition
