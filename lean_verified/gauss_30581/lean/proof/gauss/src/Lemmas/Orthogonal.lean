import Lemmas.PowerTransfer

noncomputable section
namespace GaussVanishing
open Finset

theorem root_nat_mul (n i : ℕ) (x : ℤ) :
    root n ^ ((i : ℤ)*x) = (root n ^ x)^i := by
  rw [← e_div, ← e_div]
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem root_period (n : ℕ) (hn : 0 < n) (x : ℤ) :
    (root n ^ x)^n = 1 := by
  rw [← root_nat_mul, (root_primitive n hn).zpow_eq_one_iff_dvd]
  exact dvd_mul_right _ _

theorem orth (n : ℕ) (hn : 0 < n) (x : ℤ) :
    ∑ i ∈ range n, root n ^ ((i : ℤ)*x) = if (n : ℤ) ∣ x then (n : ℂ) else 0 := by
  simp_rw [root_nat_mul]
  split_ifs with hd
  · rw [((root_primitive n hn).zpow_eq_one_iff_dvd x).mpr hd]
    simp
  · have hne := mt ((root_primitive n hn).zpow_eq_one_iff_dvd x).mp hd
    rw [geom_sum_eq hne, root_period n hn]
    simp

def fibre (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w : ℕ) (x : ℤ) :=
  ∑ k ∈ s with (w : ℤ) ∣ f k - x, V k

def freq (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w i : ℕ) :=
  ∑ k ∈ s, V k * (root w ^ f k)^i

theorem invert_freq (s : Finset ℤ) (f : ℤ → ℤ) (V : ℤ → ℂ) (w : ℕ)
    (hw : 0 < w) (x : ℤ) :
    (∑ i ∈ range w, freq s f V w i * root w ^ ((i : ℤ)*(-x))) =
      (w : ℂ) * fibre s f V w x := by
  have hn := ((root_primitive w hw).isUnit hw.ne').ne_zero
  unfold freq fibre
  simp_rw [sum_mul]
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro k _
  calc
    _ = V k * ∑ i ∈ range w, root w ^ ((i : ℤ)*(f k - x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, ← root_nat_mul, ← zpow_add₀ hn, ← mul_add, sub_eq_add_neg]
    _ = _ := by rw [orth w hw]; split <;> simp [mul_comm]

end GaussVanishing
