import Lemmas.Bridge

namespace GaussVanishing
open Finset

theorem small_integral {K : Type} [Field K] [NumberField K]
    {κ : Type} (t : Finset κ) (g : κ → K) (x : K)
    (N p : ℕ) (hn : 0 < N) (hp : 3 ≤ p) (ht : t.card ≤ 2)
    (hx : IsIntegral ℤ x) (hg : ∀ i ∈ t, g i ^ N = 1)
    (he : (p : K) * x = ∑ i ∈ t, g i) : x = 0 := by
  have bound (φ : K →+* ℂ) : ‖φ x‖ < 1 := by
    have hm := congrArg φ he
    simp only [map_mul, map_natCast, map_sum] at hm
    have hh : (p : ℝ) * ‖φ x‖ ≤ t.card := by
      calc
        _ = ‖(p : ℂ) * φ x‖ := by rw [norm_mul]; simp
        _ = ‖∑ i ∈ t, φ (g i)‖ := by rw [hm]
        _ ≤ ∑ i ∈ t, ‖φ (g i)‖ := norm_sum_le _ _
        _ = ∑ _i ∈ t, (1 : ℝ) := by
          apply sum_congr rfl
          intro i hi
          apply Complex.norm_eq_one_of_pow_eq_one _ hn.ne'
          rw [← map_pow, hg i hi, map_one]
        _ = _ := by simp
    have lt : (t.card : ℝ) < p := by exact_mod_cast (by omega : t.card < p)
    nlinarith [norm_nonneg (φ x)]
  by_contra h
  obtain ⟨n,hn',hpow⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ h hx (fun φ => (bound φ).le)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  apply (bound φ).ne
  apply Complex.norm_eq_one_of_pow_eq_one _ hn'.ne'
  rw [← map_pow, hpow, map_one]

theorem small_sum {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → ℂ) (g : κ → ℂ) (N p : ℕ) (hn : 0 < N) (hp : 3 ≤ p)
    (ht : t.card ≤ 2) (hf : ∀ i ∈ s, f i ^ N = 1) (hg : ∀ i ∈ t, g i ^ N = 1)
    (he : (p : ℂ) * (∑ i ∈ s, f i) = ∑ i ∈ t, g i) :
    ∑ i ∈ s, f i = 0 := by
  let K := IntermediateField.adjoin ℚ ({root N} : Set ℂ)
  have hr := root_primitive N hn
  have hq : IsIntegral ℚ (root N) := (hr.isIntegral hn).tower_top
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hq
  letI : NumberField K := {}
  let z : K := ⟨root N, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hz : z ^ N = 1 := by
    apply Subtype.ext
    change ((z ^ N : K) : ℂ) = ((1 : K) : ℂ)
    simpa [z] using hr.pow_eq_one
  obtain ⟨a,-,ha⟩ := sum_powers s f N hn hf
  obtain ⟨b,-,hb⟩ := sum_powers t g N hn hg
  let φ : K →+* ℂ := algebraMap K ℂ
  have hf' : φ (∑ i ∈ s, z ^ a i) = ∑ i ∈ s, f i := by
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [map_pow, ha i hi]
    rfl
  have hg' : φ (∑ i ∈ t, z ^ b i) = ∑ i ∈ t, g i := by
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [map_pow, hb i hi]
    rfl
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hn (hz.symm ▸ isIntegral_one)
  rw [← hf', ← hg'] at he
  rw [← hf', ← map_zero φ]
  apply congrArg φ
  refine small_integral t (fun i => z ^ b i) _ N p hn hp ht
    (IsIntegral.sum _ fun i _ => hi.pow _) ?_ ?_
  · intro i _
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  · apply φ.injective
    rw [map_mul, map_natCast]
    exact he

end GaussVanishing
