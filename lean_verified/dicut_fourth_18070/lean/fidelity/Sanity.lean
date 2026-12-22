import Mathlib
/-! numeric sanity of the statement shapes (not part of the statement) -/
open Real in
example : ((8 : ℝ) / 4) ^ ((1 : ℝ) / 3) > 1 := by
  have : (1:ℝ) < 8/4 := by norm_num
  exact Real.one_lt_rpow this (by norm_num)
#eval (fun k : Float => let n := 2*k+1; (n^2/8 - n/4 + 1/8 + 3/8*(2*k)^(2.0/3) - 1/4*(2*k)^(1.0/3), 3*(k/4)^(2.0/3) - (k/4)^(1.0/3))) 1
