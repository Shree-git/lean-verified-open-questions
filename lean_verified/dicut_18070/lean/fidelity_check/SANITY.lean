import Challenge

/-!
# Sanity facts about the locked statement (AI checks only)

This file imports `Challenge` and only adds facts about its definitions; it does not modify or
re-state them. Section A is proved (kernel-checked). Section B is a computable twin of `E` that
is only evaluated (`#eval`) or checked by `decide` about the twin itself; the equality of the twin
with `E` is NOT proved here.
-/

namespace TournamentPartition

/-! ## A. Proved -/

/-- Tournaments of every order exist (the transitive one), so `minPartition n` is an infimum over
a nonempty set. -/
theorem tournament_nonempty (n : ℕ) : Nonempty (Tournament n) :=
  ⟨{ arc := fun u v => u < v
     irrefl := fun v => lt_irrefl v
     asymm := fun _ _ h h' => lt_asymm h h'
     total := fun _ _ h => lt_or_gt_of_ne h }⟩

/-- The set defining `E k` is nonempty (`s = t = 0` gives `k`). -/
theorem E_set_nonempty (k : ℕ) :
    {e : ℕ | ∃ s t : ℕ, e = s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t)}.Nonempty :=
  ⟨k, 0, 0, by simp⟩

/-- `E k ≤ k`. -/
theorem E_le (k : ℕ) : E k ≤ k :=
  Nat.sInf_le ⟨0, 0, by simp⟩

/-- `E k` is attained: there are `s, t` with `E k = s² + t + |k − 2st − s − t|`. -/
theorem E_attained (k : ℕ) :
    ∃ s t : ℕ, E k = s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t) :=
  Nat.sInf_mem (E_set_nonempty k)

/-- Every candidate value is at least the infimum. -/
theorem E_le_cost (k s t : ℕ) : E k ≤ s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * s * t - s - t) :=
  Nat.sInf_le ⟨s, t, rfl⟩

theorem E_one : E 1 = 1 := by
  apply le_antisymm (E_le 1)
  obtain ⟨s, t, h⟩ := E_attained 1
  rw [h]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · simp; omega
  · have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
    omega

theorem E_four : E 4 = 2 := by
  apply le_antisymm
  · simpa using E_le_cost 4 1 1
  obtain ⟨s, t, h⟩ := E_attained 4
  rw [h]
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s
    · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      omega
    · simp only [Nat.cast_one, mul_one]
      omega
  · have : 4 ≤ s ^ 2 := by nlinarith
    omega

/-! ## B. Evaluated only (computable twin; `E = Ec` is not proved here) -/

/-- Brute-force twin of `E`: the minimum over `s, t ≤ k` (the set is never empty). -/
def Ec (k : ℕ) : ℕ :=
  ((List.range (k + 1)).flatMap fun s : ℕ => (List.range (k + 1)).map fun t : ℕ =>
    s ^ 2 + t + Int.natAbs ((k : ℤ) - 2 * (s : ℤ) * (t : ℤ) - (s : ℤ) - (t : ℤ))).foldl min k

/-- Twin values for `k = 1, …, 12`; `(k² + Ec k)/2` gives 1, 3, 6, 9, 14, 20, 26, 34, 43, 52,
63, 75, the brute-force values of `P(3), …, P(25)`. -/
theorem Ec_table : (List.range 12).map (fun i => Ec (i + 1)) = [1, 2, 3, 2, 3, 4, 3, 4, 5, 4, 5, 6] := by
  decide +kernel

theorem P_table_twin :
    (List.range 12).map (fun i => ((i + 1) ^ 2 + Ec (i + 1)) / 2) =
      [1, 3, 6, 9, 14, 20, 26, 34, 43, 52, 63, 75] := by
  decide +kernel

#eval (List.range 12).map (fun i => Ec (i + 1))

#print axioms tournament_nonempty
#print axioms E_attained
#print axioms E_one
#print axioms E_four
#print axioms Ec_table
#print axioms P_table_twin

end TournamentPartition
