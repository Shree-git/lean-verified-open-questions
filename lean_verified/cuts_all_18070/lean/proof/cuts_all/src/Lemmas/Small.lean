import Lemmas.Upper
import Lemmas.Check

/-!
# The small and the residual orders

Kernel-checked runs of the summary checker.  The declarations are checked one after the other
(`Elab.async false`) to keep the memory use low.
-/

namespace TournamentBisection

set_option Elab.async false
set_option maxRecDepth 100000

theorem chk_1 : checkOrder 1 0 = true := by decide +kernel

theorem chk_2 : checkOrder 2 0 = true := by decide +kernel

theorem chk_3 : checkOrder 3 1 = true := by decide +kernel

theorem chk_4 : checkOrder 4 0 = true := by decide +kernel

theorem chk_5 : checkOrder 5 1 = true := by decide +kernel

theorem chk_6 : checkOrder 6 2 = true := by decide +kernel

theorem chk_7 : checkOrder 7 1 = true := by decide +kernel

theorem chk_8 : checkOrder 8 2 = true := by decide +kernel

theorem chk_9 : checkOrder 9 3 = true := by decide +kernel

theorem chk_10 : checkOrder 10 2 = true := by decide +kernel

theorem chk_11 : checkOrder 11 3 = true := by decide +kernel

theorem chk_14 : checkOrder 14 4 = true := by decide +kernel

theorem chk_15 : checkOrder 15 5 = true := by decide +kernel

theorem chk_16 : checkOrder 16 4 = true := by decide +kernel

theorem chk_19 : checkOrder 19 5 = true := by decide +kernel

theorem chk_20 : checkOrder 20 6 = true := by decide +kernel

theorem chk_35_1 : checkA 35 9 1 = true := by decide +kernel

theorem chk_35_2 : checkA 35 9 2 = true := by decide +kernel

theorem chk_35_3 : checkA 35 9 3 = true := by decide +kernel

theorem chk_35_4 : checkA 35 9 4 = true := by decide +kernel

theorem chk_35_5 : checkA 35 9 5 = true := by decide +kernel

theorem chk_35_6 : checkA 35 9 6 = true := by decide +kernel

theorem chk_35_7 : checkA 35 9 7 = true := by decide +kernel

theorem chk_35_8 : checkA 35 9 8 = true := by decide +kernel

theorem chk_35_9 : checkA 35 9 9 = true := by decide +kernel

theorem chk_35_10 : checkA 35 9 10 = true := by decide +kernel

theorem chk_35_11 : checkA 35 9 11 = true := by decide +kernel

theorem chk_35_12 : checkA 35 9 12 = true := by decide +kernel

theorem chk_35_13 : checkA 35 9 13 = true := by decide +kernel

theorem chk_35_14 : checkA 35 9 14 = true := by decide +kernel

theorem chk_35_15 : checkA 35 9 15 = true := by decide +kernel

theorem chk_35_16 : checkA 35 9 16 = true := by decide +kernel

theorem chk_35_17 : checkA 35 9 17 = true := by decide +kernel

theorem chk_35_18 : checkA 35 9 18 = true := by decide +kernel

theorem chk_35_19 : checkA 35 9 19 = true := by decide +kernel

theorem chk_35 (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 2 * 9 + 1) : checkA 35 9 a = true := by
  interval_cases a
  exacts [chk_35_1, chk_35_2, chk_35_3, chk_35_4, chk_35_5, chk_35_6, chk_35_7, chk_35_8, chk_35_9, chk_35_10, chk_35_11, chk_35_12, chk_35_13, chk_35_14, chk_35_15, chk_35_16, chk_35_17, chk_35_18, chk_35_19]

theorem low_1 (T : Tournament (2 * 1 + 1)) :
    1 ^ 2 + C (2 * 1 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 0) (c := 2)
    ((C_le_pair _ 1 1 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_1) T

theorem low_2 (T : Tournament (2 * 2 + 1)) :
    2 ^ 2 + C (2 * 2 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 0) (c := 3)
    ((C_le_pair _ 1 1 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_2) T

theorem low_3 (T : Tournament (2 * 3 + 1)) :
    3 ^ 2 + C (2 * 3 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 1) (c := 4)
    ((C_le_pair _ 1 1 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_3) T

theorem low_4 (T : Tournament (2 * 4 + 1)) :
    4 ^ 2 + C (2 * 4 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 0) (c := 3)
    ((C_le_pair _ 3 3 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_4) T

theorem low_5 (T : Tournament (2 * 5 + 1)) :
    5 ^ 2 + C (2 * 5 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 1) (c := 4)
    ((C_le_pair _ 3 3 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_5) T

theorem low_6 (T : Tournament (2 * 6 + 1)) :
    6 ^ 2 + C (2 * 6 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 2) (c := 5)
    ((C_le_pair _ 3 3 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_6) T

theorem low_7 (T : Tournament (2 * 7 + 1)) :
    7 ^ 2 + C (2 * 7 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 1) (c := 4)
    ((C_le_pair _ 3 5 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_7) T

theorem low_8 (T : Tournament (2 * 8 + 1)) :
    8 ^ 2 + C (2 * 8 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 2) (c := 5)
    ((C_le_pair _ 3 5 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_8) T

theorem low_9 (T : Tournament (2 * 9 + 1)) :
    9 ^ 2 + C (2 * 9 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 3) (c := 6)
    ((C_le_pair _ 3 5 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_9) T

theorem low_10 (T : Tournament (2 * 10 + 1)) :
    10 ^ 2 + C (2 * 10 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 2) (c := 5)
    ((C_le_pair _ 3 7 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_10) T

theorem low_11 (T : Tournament (2 * 11 + 1)) :
    11 ^ 2 + C (2 * 11 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 3) (c := 6)
    ((C_le_pair _ 3 7 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_11) T

theorem low_14 (T : Tournament (2 * 14 + 1)) :
    14 ^ 2 + C (2 * 14 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 4) (c := 7)
    ((C_le_pair _ 3 9 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_14) T

theorem low_15 (T : Tournament (2 * 15 + 1)) :
    15 ^ 2 + C (2 * 15 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 5) (c := 8)
    ((C_le_pair _ 3 9 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_15) T

theorem low_16 (T : Tournament (2 * 16 + 1)) :
    16 ^ 2 + C (2 * 16 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 4) (c := 7)
    ((C_le_pair _ 3 11 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_16) T

theorem low_19 (T : Tournament (2 * 19 + 1)) :
    19 ^ 2 + C (2 * 19 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 5) (c := 8)
    ((C_le_pair _ 3 13 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_19) T

theorem low_20 (T : Tournament (2 * 20 + 1)) :
    20 ^ 2 + C (2 * 20 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 6) (c := 9)
    ((C_le_pair _ 3 13 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) (checkOrder_spec chk_20) T

theorem low_35 (T : Tournament (2 * 35 + 1)) :
    35 ^ 2 + C (2 * 35 + 1) ≤ 2 * bisectionNumber T + 1 :=
  lower_of_check (D := 9) (c := 12)
    ((C_le_pair _ 5 13 (by decide) (by decide)).trans (by decide)) (by decide) (by decide)
    (by decide) chk_35 T

/-- The orders `3 ≤ n ≤ 21`. -/
theorem small_main (k : ℕ) (hk : 1 ≤ k) (hk10 : k ≤ 10) (T : Tournament (2 * k + 1)) :
    k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  revert T
  interval_cases k
  exacts [low_1, low_2, low_3, low_4, low_5, low_6, low_7, low_8, low_9, low_10]

/-- The residual orders. -/
theorem residual_main (k : ℕ) (hk : k ∈ ({11, 14, 15, 16, 19, 20, 35} : Finset ℕ))
    (T : Tournament (2 * k + 1)) : k ^ 2 + C (2 * k + 1) ≤ 2 * bisectionNumber T + 1 := by
  revert T
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [low_11, low_14, low_15, low_16, low_19, low_20, low_35]

end TournamentBisection
