import Challenge
open TournamentPartition
set_option pp.coercions true
set_option pp.coercions.types true
set_option pp.explicit false
#print E
#print arcsFrom
#print cutValue
#print partitionNumber
#print minPartition
#print Tournament
#check @P_upper
#check @P_lower
#check @P_exact
#check @P_exact_literal
-- the cast is to ℤ before arithmetic: the inner term at k=1,s=1,t=1 is 1-2-1-1 = -3, natAbs 3
example : Int.natAbs ((1 : ℕ) - 2 * ((1:ℕ):ℤ) * ((1:ℕ):ℤ) - ((1:ℕ):ℤ) - ((1:ℕ):ℤ)) = 3 := by decide
-- E's set member at k=1, s=1, t=1 is 1+1+3 = 5 (would be 2 with truncated ℕ subtraction)
example : (5 : ℕ) ∈ {e : ℕ | ∃ s t : ℕ, e = s ^ 2 + t + Int.natAbs (((1:ℕ) : ℤ) - 2 * s * t - s - t)} :=
  ⟨1, 1, by decide⟩
-- partitionNumber of the 3-cycle is 1 and of the transitive 3-tournament is 1
#print axioms P_exact
