import Lemmas.PrimeEdges
import Lemmas.DescendA
import Lemmas.ReduceChar

namespace GaussVanishing

theorem fibre_pair {K : Type} [Field K] (p j : ℕ) (hp : p.Prime) (ho : Odd p)
    (a : ℤ) (L : ℕ) (z : K) (u b : ℤ) (hu : ¬(p : ℤ) ∣ u)
    (hb : ((p^(j+1) : ℕ) : ℤ) ∣ b)
    (hf : ∀ x : ℤ, (∑ k ∈ interval a L with ((p^(j+1) : ℕ) : ℤ) ∣ quad u b k - x, z^k) = 0) :
    Paired p (p^(j+1)) a L z := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro x hx
    have htwo : ¬(p : ℤ) ∣ 2 := by
      intro h
      have h' : p ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide : 0 < 2) h'
      exact (by have := hp.odd_iff.mp ho; omega)
    have hd : (p : ℤ) ∣ ((p^(j+1) : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : j+1 ≠ 0)
    have sep (k : ℤ) (h : (p : ℤ) ∣ k-x) : ¬(p : ℤ) ∣ k+x := by
      intro h'
      have he : (p : ℤ) ∣ 2*x := by rw [show 2*x = k+x-(k-x) by ring]; exact dvd_sub h' h
      exact hx ((hpr.dvd_or_dvd he).resolve_left htwo)
    unfold slice
    rw [← Finset.sum_union]
    · refine Eq.trans ?_ (hf (quad u b x))
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_union,Finset.mem_filter,← and_or_left,sub_neg_eq_add]
      refine and_congr_right fun _ => ?_
      rw [quad_diff,mul_add,dvd_add_left (dvd_mul_of_dvd_right hb _),mul_left_comm, Nat.cast_pow]
      constructor
      · rintro (h|h)
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
      · intro h
        have hm := hpr.pow_dvd_of_dvd_mul_left _ hu h
        by_cases h' : (p : ℤ) ∣ k-x
        · exact Or.inl (hpr.pow_dvd_of_dvd_mul_right _ (sep k h') hm)
        · exact Or.inr (hpr.pow_dvd_of_dvd_mul_left _ h' hm)
    · apply Finset.disjoint_left.mpr
      intro k hk hk'
      exact sep k (hd.trans (Finset.mem_filter.mp hk).2)
        (hd.trans (by simpa using (Finset.mem_filter.mp hk').2))
  · intro eq
    rw [eq] at hf hb ⊢
    unfold slice
    refine Eq.trans ?_ (hf 0)
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter,sub_zero,quad,dvd_add_left (dvd_mul_of_dvd_left hb k)]
    exact and_congr_right fun _ => ⟨fun h => dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _,
      fun h => hpr.dvd_of_dvd_pow ((hpr.dvd_or_dvd h).resolve_left hu)⟩

theorem fibre_dvd (s p j P : ℕ) (hp : p.Prime) (ho : Odd p)
    (a : ℤ) (L : ℕ) (θ : ℂ) (u b : ℤ) (hu : ¬(p : ℤ) ∣ u)
    (hb : ((p^(j+1) : ℕ) : ℤ) ∣ b)
    (hP : 3 ≤ P) (ht : IsPrimitiveRoot θ P) (hc : Nat.Coprime P (p^(j+1)*2^s))
    (hd : P*p^j ∣ L)
    (hf : ∀ x : ℤ, fibre (interval a L) (quad u b) (phase θ u b (2^s)) (p^(j+1)) x = 0) :
    P*p^(j+1) ∣ L := by
  obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
  by_cases hs : s = 0
  · have he : root 1 = 1 := by simpa using (root_primitive 1 (by decide)).pow_eq_one
    apply paired_dvd p j P hp ho hP hc₁ a L hd θ ht _ (by intros; norm_num)
    apply fibre_pair p j hp ho a L θ u b hu hb
    simpa only [hs,pow_zero,fibre,phase,he,one_zpow,mul_one] using hf
  let K := AlgebraicClosure (ZMod 2)
  have h2 : ¬2 ∣ P := by
    intro h
    have := (hc₂.of_dvd_left h).eq_one_of_dvd (dvd_pow_self 2 hs)
    omega
  letI : NeZero (P : K) := ⟨fun e => h2 ((CharP.cast_eq_zero_iff K 2 P).mp e)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K P
  obtain ⟨y,hy,hf'⟩ := char_drop s P (by omega) hc₂.symm θ ht z hz
  apply paired_dvd p j P hp ho hP hc₁ a L hd y hy _ (by intro e; omega)
  apply fibre_pair p j hp ho a L y u b hu hb
  intro x
  exact hf' _ (quad u b) (hf x)

end GaussVanishing
