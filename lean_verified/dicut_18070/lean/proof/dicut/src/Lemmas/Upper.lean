import Lemmas.Landau
import Lemmas.EArith

/-!
# The upper bound

A score vector realised through Landau's theorem all of whose `k`-sets have a centred
score sum of large absolute value.
-/

namespace TournamentPartition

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

theorem cons_nonneg (u : ℤ) : 0 ≤ u * (u - 1) := by
  rcases le_or_gt u 0 with h | h
  · nlinarith
  · have : 1 ≤ u := by omega
    nlinarith

theorem cutP_plus (s t e k i j m h : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hj0 : 0 ≤ j) (hh : 0 ≤ h)
    (hk : k = 2 * s * t + s + t + e) (hj : j ≤ e) (hc : i + j + m + h = k) :
    (i + j + m) * ((2 * k + 1) - (i + j + m)) ≤
      2 * |i * (s + t - k) + j * (k + s + 1 - k) + m * (k + s - k)| + (k ^ 2 + (s ^ 2 + t + e)) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hS : i * (s + t - k) + j * (k + s + 1 - k) + m * (k + s - k) = (t - k) * i + s * (k - h) + j := by
    have : i + j + m = k - h := by linarith
    have e2 : i * (s + t - k) + j * (k + s + 1 - k) + m * (k + s - k) = (t - k) * i + s * (i + j + m) + j := by ring
    rw [e2, this]
  have hx : i + j + m = k - h := by linarith
  rw [hS, hx]
  have hkt : 0 ≤ k - t := by nlinarith
  rcases le_or_gt i s with hi | hi
  · have h1 : s * t - s * h + j ≤ (t - k) * i + s * (k - h) + j := by
      nlinarith [mul_nonneg hkt (sub_nonneg.mpr hi)]
    have := le_abs_self ((t - k) * i + s * (k - h) + j)
    have := cons_nonneg (s - h)
    nlinarith
  · have h1 : 0 ≤ i - (s + 1) := by omega
    have h2 : (t - k) * i + s * (k - h) + j ≤ -(s * t + s + s * h) := by nlinarith [mul_nonneg hkt h1]
    have := neg_abs_le ((t - k) * i + s * (k - h) + j)
    nlinarith [mul_nonneg hs hh]

theorem cutP_minus (s t e k i j m h : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hj0 : 0 ≤ j) (hh : 0 ≤ h)
    (hk : k + e = 2 * s * t + s + t) (hest : e ≤ s * t) (hj : j ≤ e) (hc : i + j + m + h = k) :
    (i + j + m) * ((2 * k + 1) - (i + j + m)) ≤
      2 * |i * (s + t - k) + j * (k + s - 1 - k) + m * (k + s - k)| + (k ^ 2 + (s ^ 2 + t + e)) := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hS : i * (s + t - k) + j * (k + s - 1 - k) + m * (k + s - k) = (t - k) * i + s * (k - h) - j := by
    have : i + j + m = k - h := by linarith
    have e2 : i * (s + t - k) + j * (k + s - 1 - k) + m * (k + s - k) = (t - k) * i + s * (i + j + m) - j := by ring
    rw [e2, this]
  have hx : i + j + m = k - h := by linarith
  rw [hS, hx]
  have hkt : 0 ≤ k - t := by nlinarith
  rcases le_or_gt i s with hi | hi
  · have h1 : s * t - s * h - j ≤ (t - k) * i + s * (k - h) - j := by
      nlinarith [mul_nonneg hkt (sub_nonneg.mpr hi)]
    have := le_abs_self ((t - k) * i + s * (k - h) - j)
    have := cons_nonneg (s - h)
    nlinarith
  · have h1 : 0 ≤ i - (s + 1) := by omega
    have h2 : (t - k) * i + s * (k - h) - j ≤ -(s * t + s + s * h - e) := by nlinarith [mul_nonneg hkt h1]
    have := neg_abs_le ((t - k) * i + s * (k - h) - j)
    nlinarith [mul_nonneg hs hh]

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

/-- Realisation of a three-block score vector, and the resulting bound on `P`. -/
theorem exists_scores (k a e M p x r c : ℕ) (hn : a + e + M = 2 * k + 1)
    (hland : ∀ i j m : ℕ, i ≤ a → j ≤ e → m ≤ M →
      ((i : ℤ) + j + m) * ((i : ℤ) + j + m - 1) ≤ 2 * ((i : ℤ) * p + j * x + m * r))
    (htot : a * p + e * x + M * r = k * (2 * k + 1))
    (hcut : ∀ i j m : ℕ, i ≤ a → j ≤ e → m ≤ M → i + j + m ≤ k →
      ((i : ℤ) + j + m) * ((2 * k + 1 : ℤ) - (i + j + m)) ≤
        2 * |(i : ℤ) * ((p : ℤ) - k) + j * ((x : ℤ) - k) + m * ((r : ℤ) - k)| + c) :
    ∃ T : Tournament (2 * k + 1), 2 * partitionNumber T ≤ c := by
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
  have htotz : (a : ℤ) * ((p : ℤ) - k) + e * ((x : ℤ) - k) + M * ((r : ℤ) - k) = 0 := by
    have : ((a * p + e * x + M * r : ℕ) : ℤ) = ((k * (2 * k + 1) : ℕ) : ℤ) := by rw [htot]
    have hnz : ((a + e + M : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by rw [hn]
    push_cast at this hnz
    linear_combination this - (k : ℤ) * hnz
  refine ⟨T, partition_upper T c fun X => ?_⟩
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
  rw [hS, hcard]
  push_cast
  rcases le_or_gt (i + j + m) k with hle | hgt
  · exact hcut i j m hi hj (by omega) hle
  · have := hcut (a - i) (e - j) (M - m) (by omega) (by omega) (by omega) (by omega)
    have ci : ((a - i : ℕ) : ℤ) = a - i := by omega
    have cj : ((e - j : ℕ) : ℤ) = e - j := by omega
    have cm : ((M - m : ℕ) : ℤ) = M - m := by omega
    rw [ci, cj, cm] at this
    have hnz : ((a + e + M : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by rw [hn]
    push_cast at hnz
    have e1 : (a : ℤ) - i + (e - j) + (M - m) = (2 * k + 1) - (i + j + m) := by linarith
    have e2 : ((a : ℤ) - i) * ((p : ℤ) - k) + ((e : ℤ) - j) * ((x : ℤ) - k) + ((M : ℤ) - m) * ((r : ℤ) - k)
        = -((i : ℤ) * ((p : ℤ) - k) + j * ((x : ℤ) - k) + m * ((r : ℤ) - k)) := by
      linear_combination htotz
    rw [e1, e2, abs_neg] at this
    have e3 : ((2 * k + 1 : ℤ) - (i + j + m)) * ((2 * k + 1 : ℤ) - ((2 * k + 1) - (i + j + m)))
        = ((i : ℤ) + j + m) * ((2 * k + 1 : ℤ) - (i + j + m)) := by ring
    linarith

/-- The upper bound. -/
theorem upper_main (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : Tournament (2 * k + 1), 2 * partitionNumber T ≤ k ^ 2 + E k := by
  obtain ⟨s, t, e, hE, hes, -, h | ⟨h, ht1⟩⟩ := E_decomp k
  · rw [hE]
    have hkz : (k : ℤ) = 2 * s * t + s + t + e := by exact_mod_cast h
    refine exists_scores k (2 * s + 1) e (2 * ((2 * s + 1) * t) + e) (s + t) (k + s + 1) (k + s)
      _ ?_ ?_ ?_ ?_
    · subst h; ring
    · intro i j m hi hj hm
      have := landau_plus s t e k i j m (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) hkz (by exact_mod_cast hi)
        (by exact_mod_cast hj) (by exact_mod_cast hm)
      push_cast
      linarith
    · subst h; ring
    · intro i j m hi hj hm hc
      have := cutP_plus s t e k i j m ((k : ℤ) - (i + j + m)) (by positivity) (by positivity)
        (by positivity) (by positivity) (by push_cast; omega) hkz (by exact_mod_cast hj) (by ring)
      push_cast
      linarith
  · rw [hE]
    have hest : e ≤ s * t := le_trans hes (Nat.le_mul_of_pos_right s ht1)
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
    refine exists_scores k (2 * s + 1) e M (s + t) x (k + s) _ ?_ ?_ ?_ ?_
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
      have := cutP_minus s t e k i j m ((k : ℤ) - (i + j + m)) (by positivity) (by positivity)
        (by positivity) (by positivity) (by push_cast; omega) hkz hestz (by exact_mod_cast hj)
        (by ring)
      rw [hxz]
      push_cast
      linarith

end TournamentPartition
