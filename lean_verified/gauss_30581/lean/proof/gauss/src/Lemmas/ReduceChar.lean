import Lemmas.DescendA

namespace GaussVanishing
open Finset Polynomial

theorem zpow_scale {K : Type} [Field K] (z : K) (n : ℕ) (k : ℤ) :
    z ^ ((n : ℤ)*k) = (z^n)^k := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_natCast, ← Int.natCast_mul, zpow_natCast, zpow_natCast, pow_mul]
  | negSucc k =>
    rw [Int.negSucc_eq, mul_neg, zpow_neg, zpow_neg, ← Nat.cast_succ, ← Int.natCast_mul,
      zpow_natCast, zpow_natCast, pow_mul]

theorem zpow_mod {K : Type} [Field K] (z : K) (n : ℕ) (hn : 0 < n)
    (hz : z ^ n = 1) (k : ℤ) : z ^ (k % n).toNat = z ^ k := by
  have h : z ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega : (n : ℤ) ≠ 0))]
  calc
    _ = z ^ (k % n + (n : ℤ)*(k/n)) := by rw [zpow_add₀ h, zpow_scale, hz, one_zpow, mul_one]
    _ = _ := by rw [Int.emod_add_mul_ediv]

theorem reduce_poly {K : Type} [Field K] (s : Finset ℤ) (f : ℤ → ℤ)
    (n : ℕ) (hn : 0 < n) (z : K) (hz : z^n = 1) (hc : (cyclotomic n K).IsRoot z)
    (h : ∑ k ∈ s, root n ^ f k = 0) : ∑ k ∈ s, z ^ f k = 0 := by
  let g : Polynomial ℤ := ∑ k ∈ s, X ^ (f k % n).toNat
  have hr := root_primitive n hn
  have he : aeval (root n) g = 0 := by
    simpa [g,zpow_mod (root n) n hn hr.pow_eq_one] using h
  have hd := minpoly.isIntegrallyClosed_dvd (hr.isIntegral hn) he
  rw [← cyclotomic_eq_minpoly hr hn] at hd
  have he' : aeval z g = 0 := by
    obtain ⟨q,hq⟩ := hd
    have hh : aeval z (cyclotomic n ℤ) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
    rw [hq,map_mul,hh,zero_mul]
  simpa [g,zpow_mod z n hn hz] using he'

theorem char_drop {K : Type} [Field K] [CharP K 2] (s P : ℕ) [NeZero (P : K)]
    (hP : 0 < P) (hc : Nat.Coprime (2^s) P) (θ : ℂ) (ht : IsPrimitiveRoot θ P)
    (z : K) (hz : IsPrimitiveRoot z P) :
    ∃ y : K, IsPrimitiveRoot y P ∧ ∀ (S : Finset ℤ) (f : ℤ → ℤ),
      (∑ k ∈ S, θ^k * root (2^s) ^ f k) = 0 → ∑ k ∈ S, y^k = 0 := by
  letI : NeZero P := ⟨hP.ne'⟩
  have hr := root_primitive P hP
  obtain ⟨r, -, er⟩ := hr.eq_pow_of_pow_eq_one ht.pow_eq_one
  have hcop := (hr.pow_iff_coprime hP r).mp (er.symm ▸ ht)
  let m := 2^s
  have hm : 0 < m := pow_pos (by decide) _
  have hn := Nat.mul_pos hm hP
  have hnz := ((root_primitive _ hn).isUnit hn.ne').ne_zero
  have hz' := (hz.isUnit hP.ne').ne_zero
  refine ⟨(z^m)^r, (hz.pow_of_coprime m hc).pow_of_coprime r hcop, ?_⟩
  intro S f h
  let g := fun k : ℤ => ((m*r : ℕ) : ℤ)*k + (P : ℤ)*f k
  have h₁ : root (m*P) ^ m = root P := by
    rw [Nat.mul_comm]
    simpa using scale_down P m hm 1
  have h₂ : root (m*P) ^ P = root m := by simpa using scale_down m P hP 1
  have he : ∑ k ∈ S, root (m*P) ^ g k = 0 := by
    simp only [g, zpow_add₀ hnz, zpow_scale, pow_mul, h₁, h₂, er]
    exact h
  have hh : (cyclotomic (m*P) K).IsRoot z :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := 2) (k := s)).mpr hz
  have hr' : z^(m*P) = 1 := by rw [Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hz₁ := reduce_poly S g (m*P) hn z hr' hh he
  simpa only [g, zpow_add₀ hz', zpow_scale, pow_mul, hz.pow_eq_one, one_zpow, mul_one] using hz₁

end GaussVanishing
