import Lemmas.Fourth.UpperPhase

namespace TournamentPartition
namespace FourthUpper

theorem eval (k s t : ℕ) :
    (E k : ℝ) ≤ (s:ℝ)^2+t+|(k:ℝ)-2*s*t-s-t| := by
  let z : ℤ := k-2*(s:ℤ)*t-s-t
  have h : E k ≤ s^2+t+z.natAbs := Nat.sInf_le ⟨s,t,rfl⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_pow,← Int.cast_natCast (R := ℝ) z.natAbs,
    Int.natCast_natAbs,Int.cast_abs] at hh
  unfold z at hh
  push_cast at hh
  exact hh

theorem cost (k s : ℕ) (t : ℤ) {f δ : ℝ}
    (hf : (2*(s:ℝ)+1)*f = k-(s:ℝ)) (hf0 : 0 ≤ f) (ht : |f-t| ≤ δ) :
    (E k : ℝ) ≤ (s:ℝ)^2+f+(2*s+2)*δ := by
  obtain ⟨v,hv⟩ : ∃ v : ℕ, |f-v| ≤ δ := by
    by_cases h : 0 ≤ t
    · exact ⟨t.toNat, by rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h]; exact ht⟩
    · refine ⟨0,?_⟩
      have hn : (t:ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
      rw [Nat.cast_zero,sub_zero,abs_of_nonneg hf0]
      linarith [(abs_le.mp ht).2]
  have id : (k:ℝ)-2*s*v-s-v = (2*(s:ℝ)+1)*(f-v) := by linarith
  refine (eval k s v).trans ?_
  rw [id,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(s:ℝ)+1)]
  linarith [(abs_le.mp hv).1, mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*(s:ℝ)+1)]

theorem continuous_cost {s f w : ℝ} (hs : 1 ≤ s+1/2) (hw : w ≤ s+1/2)
    (hf : (2*s+1)*f = 4*w^3-s) :
    s^2+f ≤ 3*w^2-w+3*(s+1/2-w)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*s+1 by linarith)
  have h1 := mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (s+1/2-w))
  have h2 := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ s+1/2 by linarith)
  linarith

theorem finish {k : ℕ} {c u L : ℝ} (hc : 64 ≤ c) (hu : 1 ≤ u) (hu4 : u^4=c)
    (hc3 : c^3=2*(k:ℝ)+1) (hl : 1 ≤ L) (hlc : 6*L+1 ≤ c) (hl2 : L^2 ≤ u^3)
    (s : ℕ) (t : ℤ) (hs : (c-1)/2 ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ (c-1)/2+3*L)
    (ht : |c^3/(2*(2*(s:ℝ)+1))-1/2-t| ≤ 109/u) :
    (E k : ℝ) ≤ 3*kappa k^2-kappa k+268*u^3 := by
  have hc0 : 0 < c := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ kappa k := by unfold kappa; positivity
  have hw3 : kappa k^3=(k:ℝ)/4 := cubic _ (by positivity)
  have hwc : 2*kappa k ≤ c := by
    apply (pow_le_pow_iff_left₀ (by positivity) hc0.le (by decide : 3 ≠ 0)).mp
    linarith
  have hcw : c ≤ 2*kappa k + 1 := by
    apply (pow_le_pow_iff_left₀ hc0.le (by positivity) (by decide : 3 ≠ 0)).mp
    linarith [sq_nonneg (kappa k)]
  have hsc : 2*(s:ℝ)+2 ≤ 2*c := by linarith
  let f := c^3/(2*(2*(s:ℝ)+1))-1/2
  have hf : (2*(s:ℝ)+1)*f = (k:ℝ)-s := by
    unfold f
    rw [hc3]
    field_simp
    <;> ring
  have hf0 : 0 ≤ f := by
    have hs1 : (s:ℝ) ≤ (k:ℝ) := by
      have hc1 : 2 ≤ c^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hc1 hc0.le]
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(s:ℝ)+1 by positivity)
    rw [hf]
    exact sub_nonneg.mpr hs1
  have hcont := continuous_cost (s := (s:ℝ)) (w := kappa k) (f := f)
    (by linarith) (by linarith) (by linarith)
  have hs2 : ((s:ℝ)+1/2-kappa k)^2 ≤ (4*L)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have herr : (2*(s:ℝ)+2)*(109/u) ≤ 218*u^3 := by
    rw [← mul_div_assoc,div_le_iff₀ hu0]
    linarith
  refine (cost k s t hf hf0 ht).trans ?_
  linarith [pow_nonneg hu0.le 3]

theorem scales (n : ℝ) (hn : 64^3 ≤ n) :
    ∃ c u : ℝ, 64 ≤ c ∧ 1 ≤ u ∧ u^4=c ∧ c^3=n ∧ u^3=n^((1:ℝ)/4) := by
  have hn0 : 0 ≤ n := by linarith
  let c := n ^ ((1:ℝ)/3)
  let u := c ^ ((1:ℝ)/4)
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hc3 : c^3=n := cubic _ hn0
  have hu4 : u^4=c := by simpa [u] using Real.rpow_inv_natCast_pow (n := 4) hc0 (by decide)
  have hc : 64 ≤ c := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hc0 (by decide : 3 ≠ 0)).mp
    rwa [hc3]
  have hu : 1 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hu0 (by decide : 4 ≠ 0)).mp
    linarith
  refine ⟨c,u,hc,hu,hu4,hc3,?_⟩
  have hr : (n^((1:ℝ)/4))^4=n := by
    simpa using Real.rpow_inv_natCast_pow (n := 4) hn0 (by decide)
  have he : (u^3)^4=(n^((1:ℝ)/4))^4 := by
    rw [hr, ← hc3, ← hu4]
    ring
  exact le_antisymm
    ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp he.le)
    ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp he.ge)

end FourthUpper

open FourthUpper in
theorem E_le_core (k : ℕ) (hk : 64 ^ 3 ≤ 2 * k + 1) :
    (E k : ℝ) ≤ 3 * kappa k ^ 2 - kappa k + 268 * ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨c,u,hc,hu,hu4,hc3,hu3⟩ := scales ((2*k+1:ℕ):ℝ) (by exact_mod_cast hk)
  obtain ⟨r,hqu,ha⟩ := dirichlet (-c-4*((c-1)/2)) u hu
  let q : ℝ := r.den
  have hq : 1 ≤ q := by unfold q; exact_mod_cast r.den_pos
  have hqp : 0 < q := by linarith
  have hcp : 0 < c := by linarith
  let L := (c/q)^((1:ℝ)/3)
  have hl : 0 < L := by unfold L; positivity
  have he : q*L^3=c := by
    unfold L
    rw [cubic _ (by positivity)]
    field_simp
  obtain ⟨hul,hlc,_,hl2⟩ := length_bounds hc hu hu4 hq hqu hl he
  obtain ⟨s,t,hs,hs',ht⟩ := phase r (q := q) rfl hc hu hu4 hqu hl he ha
  rw [← hu3]
  push_cast at hc3
  exact finish hc hu hu4 hc3 (hu.trans hul) hlc hl2 s t hs hs' ht

end TournamentPartition
