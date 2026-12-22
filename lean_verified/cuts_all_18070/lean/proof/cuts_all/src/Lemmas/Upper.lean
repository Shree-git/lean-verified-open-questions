import Lemmas.Landau

/-!
# The upper bound

A score vector realised through Landau's theorem all of whose `k`-sets have a centred
score sum of large absolute value.
-/

namespace TournamentBisection

open Finset
open scoped Classical

/-! ### Arithmetic -/

theorem landau_plus (s t e k i j m : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hm0 : 0 ≤ m)
    (hk : k = 2 * s * t + s + t + e)
    (hi : i ≤ 2 * s + 1) (hj : j ≤ e) (hm : m ≤ 2 * ((2 * s + 1) * t) + e) :
    (i + j + m) * (i + j + m - 1) ≤ 2 * (i * (s + t) + j * (k + s + 1) + m * (k + s)) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hr0 : 0 ≤ j + m := by linarith
  have hq : 0 ≤ 2 * (k - s) - (j + m) := by nlinarith
  rcases lt_or_eq_of_le hi with h | h
  · have h' : 0 ≤ 4 * s + 1 - 2 * i := by omega
    nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi), mul_nonneg hi0 ht, mul_nonneg hr0 hq,
      mul_nonneg hr0 h']
  · subst h
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · have hj' : j = 0 := by linarith
      have hm' : m = 0 := by linarith
      subst hj' hm'
      nlinarith
    · have h1 : 0 ≤ j + m - 1 := by omega
      nlinarith [mul_nonneg h1 hq]

theorem landau_minus (s t e k i j m : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hm0 : 0 ≤ m)
    (hk : k + e = 2 * s * t + s + t) (hest : e ≤ s * t)
    (hi : i ≤ 2 * s + 1) (hj : j ≤ e) (hm : m + 3 * e ≤ 2 * ((2 * s + 1) * t)) :
    (i + j + m) * (i + j + m - 1) ≤ 2 * (i * (s + t) + j * (k + s - 1) + m * (k + s)) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hr0 : 0 ≤ j + m := by linarith
  have hq : 0 ≤ 2 * (k - s) - (j + m) := by nlinarith
  rcases lt_or_eq_of_le hi with h | h
  · have h' : 0 ≤ 4 * s - 2 * i := by omega
    rcases eq_or_lt_of_le hq with h0 | h0
    · nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi), mul_nonneg hi0 ht, mul_nonneg hr0 h']
    · have h1 : 0 ≤ 2 * (k - s) - (j + m) - 1 := by omega
      nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi), mul_nonneg hi0 ht, mul_nonneg hr0 h',
        mul_nonneg hr0 h1]
  · subst h
    nlinarith [mul_nonneg hr0 hq]

theorem cut_plus (s t e k i j m : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hj0 : 0 ≤ j)
    (hk : k = 2 * s * t + s + t + e) (hj : j ≤ e) (hc : i + j + m = k) :
    k + 1 ≤ 2 * |i * (s + t - k) + j * (k + s + 1 - k) + m * (k + s - k)| + (s + t + 1 + e) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hS : i * (s + t - k) + j * (k + s + 1 - k) + m * (k + s - k) = (t - k) * i + s * k + j := by
    rw [← hc]; ring
  rw [hS]
  have hkt : 0 ≤ k - t := by nlinarith
  rcases le_or_gt i s with h | h
  · have : s * t + j ≤ (t - k) * i + s * k + j := by nlinarith [mul_nonneg hkt (sub_nonneg.mpr h)]
    have := le_abs_self ((t - k) * i + s * k + j)
    linarith
  · have h1 : 0 ≤ i - (s + 1) := by omega
    have : (t - k) * i + s * k + j ≤ -(s * t) := by nlinarith [mul_nonneg hkt h1]
    have := neg_abs_le ((t - k) * i + s * k + j)
    linarith

theorem cut_minus (s t e k i j m : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hj0 : 0 ≤ j)
    (hk : k + e = 2 * s * t + s + t) (hest : e ≤ s * t) (hj : j ≤ e) (hc : i + j + m = k) :
    k + 1 ≤ 2 * |i * (s + t - k) + j * (k + s - 1 - k) + m * (k + s - k)| + (s + t + 1 + e) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hS : i * (s + t - k) + j * (k + s - 1 - k) + m * (k + s - k) = (t - k) * i + s * k - j := by
    rw [← hc]; ring
  rw [hS]
  have hkt : 0 ≤ k - t := by nlinarith
  rcases le_or_gt i s with h | h
  · have : s * t - j ≤ (t - k) * i + s * k - j := by nlinarith [mul_nonneg hkt (sub_nonneg.mpr h)]
    have := le_abs_self ((t - k) * i + s * k - j)
    linarith
  · have h1 : 0 ≤ i - (s + 1) := by omega
    have : (t - k) * i + s * k - j ≤ -(s * t - e) := by nlinarith [mul_nonneg hkt h1]
    have := neg_abs_le ((t - k) * i + s * k - j)
    linarith

/-! ### The score vector -/

/-- Three blocks of vertices with constant target out-degrees `p`, `x`, `r`. -/
def scoreVec (n a e p x r : ℕ) : Fin n → ℕ :=
  fun v => if v.val < a then p else if v.val < a + e then x else r

theorem card_le_of_val {n : ℕ} (B : Finset (Fin n)) (lo hi : ℕ)
    (h : ∀ v ∈ B, lo ≤ v.val ∧ v.val < hi) : B.card ≤ hi - lo := by
  have h1 : B.card ≤ (Finset.Ico lo hi).card := by
    refine Finset.card_le_card_of_injOn (fun v => v.val) ?_ ?_
    · intro v hv
      exact Finset.mem_Ico.mpr (h v hv)
    · intro a _ b _ hab
      exact Fin.ext hab
  rwa [Nat.card_Ico] at h1

theorem sum_scoreVec (n a e p x r : ℕ) (A : Finset (Fin n)) :
    ∃ i j m : ℕ, i ≤ a ∧ j ≤ e ∧ m ≤ n - (a + e) ∧ A.card = i + j + m ∧
      ∑ v ∈ A, scoreVec n a e p x r v = i * p + j * x + m * r := by
  refine ⟨(A.filter (fun v => v.val < a)).card,
    ((A.filter (fun v => ¬ v.val < a)).filter (fun v => v.val < a + e)).card,
    ((A.filter (fun v => ¬ v.val < a)).filter (fun v => ¬ v.val < a + e)).card, ?_, ?_, ?_, ?_, ?_⟩
  · have := card_le_of_val (A.filter (fun v => v.val < a)) 0 a (by
      intro v hv
      exact ⟨Nat.zero_le _, (mem_filter.mp hv).2⟩)
    simpa using this
  · have := card_le_of_val ((A.filter (fun v => ¬ v.val < a)).filter (fun v => v.val < a + e))
      a (a + e) (by
        intro v hv
        have h1 := mem_filter.mp hv
        have h2 := (mem_filter.mp h1.1).2
        exact ⟨by omega, h1.2⟩)
    omega
  · have := card_le_of_val ((A.filter (fun v => ¬ v.val < a)).filter (fun v => ¬ v.val < a + e))
      (a + e) n (by
        intro v hv
        have h1 := mem_filter.mp hv
        exact ⟨by omega, v.isLt⟩)
    exact this
  · have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun v => v.val < a)
    have h2 := Finset.card_filter_add_card_filter_not (s := A.filter (fun v => ¬ v.val < a))
      (fun v => v.val < a + e)
    omega
  · unfold scoreVec
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul]
    ring

theorem choose_two_odd (k : ℕ) : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
  have h := two_mul_choose_two (2 * k + 1)
  have : (2 * (((2 * k + 1).choose 2 : ℕ) : ℤ)) = 2 * ((k * (2 * k + 1) : ℕ) : ℤ) := by
    rw [h]; push_cast; ring
  omega

/-- Realisation of a three-block score vector, and the resulting bound on `ℬ`. -/
theorem exists_scores (k a e M p x r c : ℕ) (hn : a + e + M = 2 * k + 1)
    (hland : ∀ i j m : ℕ, i ≤ a → j ≤ e → m ≤ M →
      ((i : ℤ) + j + m) * ((i : ℤ) + j + m - 1) ≤ 2 * ((i : ℤ) * p + j * x + m * r))
    (htot : a * p + e * x + M * r = k * (2 * k + 1))
    (hcut : ∀ i j m : ℕ, i ≤ a → j ≤ e → m ≤ M → i + j + m = k →
      (k : ℤ) + 1 ≤ 2 * |(i : ℤ) * ((p : ℤ) - k) + j * ((x : ℤ) - k) + m * ((r : ℤ) - k)| + c) :
    ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + c := by
  have hd : ∀ A : Finset (Fin (2 * k + 1)),
      A.card.choose 2 ≤ ∑ v ∈ A, scoreVec (2 * k + 1) a e p x r v := by
    intro A
    obtain ⟨i, j, m, hi, hj, hm, hcard, hsum⟩ := sum_scoreVec (2 * k + 1) a e p x r A
    have h2 := two_mul_choose_two A.card
    have h3 := hland i j m hi hj (by omega)
    rw [hsum]
    rw [hcard] at h2 ⊢
    push_cast at h2
    have : (2 * (((i + j + m).choose 2 : ℕ) : ℤ)) ≤ 2 * ((i * p + j * x + m * r : ℕ) : ℤ) := by
      push_cast
      linarith
    omega
  have hsumd : ∑ v, scoreVec (2 * k + 1) a e p x r v = (2 * k + 1).choose 2 := by
    obtain ⟨i, j, m, hi, hj, hm, hcard, hsum⟩ := sum_scoreVec (2 * k + 1) a e p x r univ
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hi' : i = a := by omega
    have hj' : j = e := by omega
    have hm' : m = M := by omega
    rw [hsum, hi', hj', hm', htot, choose_two_odd]
  obtain ⟨T, hT⟩ := landau _ hd hsumd
  refine ⟨T, upper_of_forall T c fun X hX => ?_⟩
  obtain ⟨i, j, m, hi, hj, hm, hcard, hsum⟩ := sum_scoreVec (2 * k + 1) a e p x r X
  have hS : scoreSum T k X = (i : ℤ) * ((p : ℤ) - k) + j * ((x : ℤ) - k) + m * ((r : ℤ) - k) := by
    unfold scoreSum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ v ∈ X, (outDeg T v : ℤ) = ((i * p + j * x + m * r : ℕ) : ℤ) := by
      rw [← hsum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [hT v]
    rw [h1, hcard]
    push_cast
    ring
  rw [hS]
  exact hcut i j m hi hj (by omega) (by omega)

/-! ### The function `C` -/

theorem C_le_pair (n x y : ℕ) (hx : Odd x) (hy : Odd y) :
    C n ≤ (x + y + Int.natAbs ((n : ℤ) - (x : ℤ) * (y : ℤ))) / 2 :=
  Nat.sInf_le ⟨x, y, hx, hy, rfl⟩

theorem C_mem (n : ℕ) : ∃ x y : ℕ, Odd x ∧ Odd y ∧
    C n = (x + y + Int.natAbs ((n : ℤ) - (x : ℤ) * (y : ℤ))) / 2 :=
  Nat.sInf_mem (s := {c | ∃ x y : ℕ, Odd x ∧ Odd y ∧
    c = (x + y + Int.natAbs ((n : ℤ) - (x : ℤ) * (y : ℤ))) / 2})
    ⟨_, 1, 1, odd_one, odd_one, rfl⟩

theorem C_le_succ (k : ℕ) : C (2 * k + 1) ≤ k + 1 := by
  have h := C_le_pair (2 * k + 1) 1 (2 * k + 1) odd_one ⟨k, rfl⟩
  have h0 : (((2 * k + 1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) : ℤ) = 0 := by
    push_cast; ring
  rw [h0] at h
  simp only [Int.natAbs_zero] at h
  omega

/-- A minimising pair `(2s+1, 2t+1)` with `n = (2s+1)(2t+1) ± 2e`. -/
theorem C_decomp (k : ℕ) : ∃ s t e : ℕ, C (2 * k + 1) = s + t + 1 + e ∧
    (k = 2 * s * t + s + t + e ∨ k + e = 2 * s * t + s + t) := by
  obtain ⟨x, y, ⟨s, rfl⟩, ⟨t, rfl⟩, hC⟩ := C_mem (2 * k + 1)
  have hcast : ((2 * s + 1 : ℕ) : ℤ) * ((2 * t + 1 : ℕ) : ℤ)
      = ((2 * (2 * s * t + s + t) + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast] at hC
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * s * t + s + t := ⟨_, rfl⟩
  rw [← hq] at hC
  rcases le_or_gt q k with h | h
  · exact ⟨s, t, k - q, by omega, Or.inl (by rw [← hq]; omega)⟩
  · exact ⟨s, t, q - k, by omega, Or.inr (by rw [← hq]; omega)⟩

/-- The upper bound. -/
theorem upper_main (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * bisectionNumber T + 1 ≤ k ^ 2 + C (2 * k + 1) := by
  obtain ⟨s, t, e, hC, h | h⟩ := C_decomp k
  · rw [hC]
    have hkz : (k : ℤ) = 2 * s * t + s + t + e := by exact_mod_cast h
    refine exists_scores k (2 * s + 1) e (2 * ((2 * s + 1) * t) + e) (s + t) (k + s + 1) (k + s)
      (s + t + 1 + e) ?_ ?_ ?_ ?_
    · subst h; ring
    · intro i j m hi hj hm
      have := landau_plus s t e k i j m (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) hkz (by exact_mod_cast hi)
        (by exact_mod_cast hj) (by exact_mod_cast hm)
      push_cast
      linarith
    · subst h; ring
    · intro i j m hi hj hm hc
      have := cut_plus s t e k i j m (by positivity) (by positivity) (by positivity)
        (by positivity) hkz (by exact_mod_cast hj) (by exact_mod_cast hc)
      push_cast
      linarith
  · rw [hC]
    have hle := C_le_succ k
    rw [hC] at hle
    have hest : e ≤ s * t := by
      have : k + e = 2 * (s * t) + s + t := by rw [h]; ring
      generalize s * t = q at this
      omega
    have hkz : (k : ℤ) + e = 2 * s * t + s + t := by exact_mod_cast h
    have hestz : (e : ℤ) ≤ s * t := by exact_mod_cast hest
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M + 3 * e = 2 * ((2 * s + 1) * t) :=
      ⟨2 * ((2 * s + 1) * t) - 3 * e, by
        have : 2 * ((2 * s + 1) * t) = 4 * (s * t) + 2 * t := by ring
        rw [this]
        generalize s * t = q at hest
        omega⟩
    obtain ⟨x, hx⟩ : ∃ x : ℕ, x + 1 = k + s := ⟨k + s - 1, by omega⟩
    have hMz : (M : ℤ) = 2 * ((2 * s + 1) * t) - 3 * e := by
      have : ((M + 3 * e : ℕ) : ℤ) = ((2 * ((2 * s + 1) * t) : ℕ) : ℤ) := by rw [hM]
      push_cast at this
      linarith
    have hxz : (x : ℤ) = k + s - 1 := by
      have : ((x + 1 : ℕ) : ℤ) = ((k + s : ℕ) : ℤ) := by rw [hx]
      push_cast at this
      linarith
    refine exists_scores k (2 * s + 1) e M (s + t) x (k + s) (s + t + 1 + e) ?_ ?_ ?_ ?_
    · zify
      rw [hMz]
      linarith
    · intro i j m hi hj hm
      have hmz : (m : ℤ) + 3 * e ≤ 2 * ((2 * s + 1) * t) := by
        have : (m : ℤ) ≤ M := by exact_mod_cast hm
        linarith
      have := landau_minus s t e k i j m (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) hkz hestz (by exact_mod_cast hi)
        (by exact_mod_cast hj) hmz
      rw [hxz]
      push_cast
      linarith
    · zify
      rw [hMz, hxz]
      have hk' : (k : ℤ) = 2 * s * t + s + t - e := by linarith
      rw [hk']
      ring
    · intro i j m hi hj hm hc
      have := cut_minus s t e k i j m (by positivity) (by positivity) (by positivity)
        (by positivity) hkz hestz (by exact_mod_cast hj) (by exact_mod_cast hc)
      rw [hxz]
      push_cast
      linarith

end TournamentBisection
