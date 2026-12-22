import Lemmas.UnitKernel
import Lemmas.Orthogonal

/-! Vanishing of a root-of-unity sum at frequency one is unchanged when the
exponent map moves differences by units. The proof compares the total energy
over all unit frequencies. -/

open Finset ComplexConjugate

noncomputable section

namespace GaussVanishing

/-- The sum at the unit frequency `c`. -/
def redF (s : Finset ℤ) (V : ℤ → ℂ) (h : ℤ → ℤ) (P : ℕ) (c : ℤ) : ℂ :=
  ∑ k ∈ s, V k * root P ^ (c * h k)

theorem red_root_conj (P : ℕ) (m : ℤ) : conj (root P ^ m) = root P ^ (-m) := by
  rw [← e_div, ← e_div]
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem red_root_ne (P : ℕ) : root P ≠ 0 := by
  unfold root e
  exact Complex.exp_ne_zero _

theorem red_energy (s : Finset ℤ) (V : ℤ → ℂ) (h : ℤ → ℤ) (P : ℕ) [NeZero P] :
    (∑ c : (ZMod P)ˣ, redF s V h P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V h P ((c.val.val : ℕ) : ℤ))) =
      ∑ k ∈ s, ∑ l ∈ s, V k * conj (V l) *
        ∑ c : (ZMod P)ˣ, root P ^ (((c.val.val : ℕ) : ℤ) * (h k - h l)) := by
  unfold redF
  have hterm : ∀ (c : ℤ) (k l : ℤ),
      V k * root P ^ (c * h k) * conj (V l * root P ^ (c * h l)) =
        V k * conj (V l) * root P ^ (c * (h k - h l)) := by
    intro c k l
    rw [map_mul, red_root_conj, show c * (h k - h l) = c * h k + -(c * h l) by ring,
      zpow_add₀ (red_root_ne P)]
    ring
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem red_energy_zero (s : Finset ℤ) (V : ℤ → ℂ) (h : ℤ → ℤ) (P : ℕ) [NeZero P]
    (hz : (∑ c : (ZMod P)ˣ, redF s V h P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V h P ((c.val.val : ℕ) : ℤ))) = 0) :
    ∑ k ∈ s, V k * root P ^ h k = 0 := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  simp_rw [Complex.mul_conj] at hz
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Complex.normSq_nonneg _)] at hz
  have h1 := Complex.normSq_eq_zero.mp (hz 1 (Finset.mem_univ _))
  rw [← h1]
  unfold redF
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [root_eq P hP, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    Units.val_one]
  ring

theorem red_pow_mod (z : ℂ) (w : ℕ) (hz : z ^ w = 1) (n : ℕ) : z ^ n = z ^ (n % w) := by
  conv_lhs => rw [← Nat.div_add_mod n w, pow_add, pow_mul, hz, one_pow, one_mul]

theorem red_transfer (s : Finset ℤ) (g : ℤ → ℤ) (P w : ℕ) [NeZero P] (hw : 0 < w)
    (hc : Nat.Coprime P w) (V : ℤ → ℂ) (hV : ∀ k ∈ s, V k ^ w = 1)
    (hz : ∑ k ∈ s, V k * root P ^ g k = 0) (c : (ZMod P)ˣ) :
    redF s V g P ((c.val.val : ℕ) : ℤ) = 0 := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set cv : ℕ := c.val.val
  obtain ⟨c', hcP, hcw⟩ := Nat.chineseRemainder hc cv 1
  have hcop : Nat.Coprime c' (w * P) := by
    apply Nat.Coprime.mul_right
    · show Nat.gcd c' w = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, hcw, ← Nat.gcd_rec]
      exact Nat.gcd_one_right w
    · show Nat.gcd c' P = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, hcP, ← Nat.gcd_rec, Nat.gcd_comm]
      exact ZMod.val_coe_unit_coprime c
  have hf : ∀ k ∈ s, (V k * root P ^ g k) ^ (w * P) = 1 := by
    intro k hk
    rw [mul_pow, pow_mul, hV k hk, one_pow, one_mul, mul_comm, pow_mul,
      root_period P hP, one_pow]
  have := power_zero s (fun k => V k * root P ^ g k) (w * P) c'
    (Nat.mul_pos hw hP) hcop hf hz
  rw [← this]
  unfold redF
  refine Finset.sum_congr rfl fun k hk => ?_
  show V k * root P ^ ((cv : ℤ) * g k) = (V k * root P ^ g k) ^ c'
  rw [mul_pow, ← root_nat_mul]
  congr 1
  · rw [red_pow_mod (V k) w (hV k hk) c', hcw, ← red_pow_mod (V k) w (hV k hk), pow_one]
  · rw [root_eq P hP]
    have hd : (P : ℤ) ∣ (c' : ℤ) - (cv : ℤ) := by
      have := (Nat.modEq_iff_dvd.mp hcP)
      rw [dvd_sub_comm]
      exact this
    rw [← sub_mul]
    exact Dvd.dvd.mul_right (by rw [dvd_sub_comm]; exact hd) _

theorem red_dir (s : Finset ℤ) (g h : ℤ → ℤ) (P w : ℕ) [NeZero P] (hw : 0 < w)
    (hc : Nat.Coprime P w) (V : ℤ → ℂ) (hV : ∀ k ∈ s, V k ^ w = 1)
    (hE : (∑ c : (ZMod P)ˣ, redF s V g P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V g P ((c.val.val : ℕ) : ℤ))) =
      ∑ c : (ZMod P)ˣ, redF s V h P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V h P ((c.val.val : ℕ) : ℤ)))
    (hz : ∑ k ∈ s, V k * root P ^ g k = 0) :
    ∑ k ∈ s, V k * root P ^ h k = 0 := by
  apply red_energy_zero s V h P
  rw [← hE]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [red_transfer s g P w hw hc V hV hz c, zero_mul]

theorem relabel (s : Finset ℤ) (g : ℤ → ℤ) (P w : ℕ) (hp : 0 < P) (hw : 0 < w)
    (hc : Nat.Coprime P w) (V : ℤ → ℂ) (hV : ∀ k ∈ s, V k ^ w = 1)
    (hg : ∀ x y : ℤ, ∃ b : ℤ, Int.gcd b P = 1 ∧ g x - g y = (x-y)*b) :
    (∑ k ∈ s, V k * root P ^ g k) = 0 ↔ (∑ k ∈ s, V k * root P ^ k) = 0 := by
  have : NeZero P := ⟨hp.ne'⟩
  have hE : (∑ c : (ZMod P)ˣ, redF s V g P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V g P ((c.val.val : ℕ) : ℤ))) =
      ∑ c : (ZMod P)ˣ, redF s V (fun k => k) P ((c.val.val : ℕ) : ℤ) *
        conj (redF s V (fun k => k) P ((c.val.val : ℕ) : ℤ)) := by
    rw [red_energy, red_energy]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    obtain ⟨b, hb, hgb⟩ := hg k l
    rw [hgb, ← unit_kernel P (k - l) b hb]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring_nf
  constructor
  · exact red_dir s g (fun k => k) P w hw hc V hV hE
  · exact red_dir s (fun k => k) g P w hw hc V hV hE.symm

end GaussVanishing
