import Lemmas.Upper

/-!
# Assembly of the cases

The lower bound for all orders from its three cases, and the exact value from both bounds.
The cases are hypotheses here; they are proved in other files.
-/

namespace TournamentBisection

/-- The statement of the lower bound for the order `2 k + 1`. -/
def LowerAt (k : ℕ) : Prop :=
  ∀ T : Tournament (2 * k + 1), k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1

/-- The lower bound for all orders from the large case, the residual orders, the small orders
and the arithmetic fact that all other orders are large. -/
theorem lower_assembly
    (hlarge : ∀ k : ℕ, 1 ≤ k → 4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ) → LowerAt k)
    (hres : ∀ k : ℕ, k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ) → LowerAt k)
    (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → LowerAt k)
    (hgap : ∀ k : ℕ, 11 ≤ k → k ∉ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ) →
      4 * ((C (2 * k + 1) : ℤ) - 3) < (k : ℤ))
    (k : ℕ) (hk : 1 ≤ k) : LowerAt k := by
  rcases Nat.lt_or_ge k 11 with h | h
  · exact hsmall k hk (by omega)
  · by_cases hmem : k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ)
    · exact hres k hmem
    · exact hlarge k hk (hgap k h hmem)

/-- The exact value from the two bounds. -/
theorem exact_of_bounds (k : ℕ)
    (hup : ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + C (2 * k + 1))
    (hlow : LowerAt k) :
    2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1) := by
  obtain ⟨T, hT⟩ := hup
  have hne : (Set.range (bisectionNumber : Tournament (2 * k + 1) → ℕ)).Nonempty := ⟨_, T, rfl⟩
  have h1 : minBisection (2 * k + 1) ≤ bisectionNumber T := Nat.sInf_le ⟨T, rfl⟩
  obtain ⟨T', hT'⟩ := Nat.sInf_mem hne
  have h2 := hlow T'
  have h3 : bisectionNumber T' = minBisection (2 * k + 1) := hT'
  rw [h3] at h2
  omega

/-- The literal form of the exact value. -/
theorem literal_of_exact (k : ℕ)
    (h : 2 * minBisection (2 * k + 1) + 1 = k ^ 2 + C (2 * k + 1)) :
    minBisection (2 * k + 1) = (k ^ 2 + C (2 * k + 1) - 1) / 2 := by
  omega

end TournamentBisection
