import Lemmas.OddStepA
import Lemmas.EvenA
import Lemmas.ReflectA
import Lemmas.Goals

namespace GaussVanishing

theorem hit_all (W : ℕ) : AHit W := by
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro s n hn hw u b hu θ P ht hp hc a L hz
    by_cases h : n = 1
    · subst n
      rw [mul_one] at hw
      subst W
      by_cases hs : s ≤ 1
      · exact small_A s hs u b hu θ P ht hp hc a L hz
      obtain ⟨j,rfl⟩ : ∃ j, s = j+2 := ⟨s-2,by omega⟩
      rcases Int.even_or_odd b with he|ho
      · obtain ⟨v,rfl⟩ := even_iff_two_dvd.mp he
        exact even_A j u v hu θ P ht hp hc a L hz
          (ih (2^j) (Nat.pow_lt_pow_right (by decide) (by omega)))
      · exact reflect_A j P u b a L hu ho θ ht hp hc hz
    · exact odd_step s n W hn hw u b hu θ P ht hp hc a L hz ih h

theorem coreA : GoalA := by
  intro s n W hn hw u b hu θ P hθ hp hc a L
  have ht : IsPrimitiveRoot θ P := hθ ▸ IsPrimitiveRoot.orderOf θ
  exact ⟨hit_all W s n hn hw u b hu θ P ht hp hc a L,
    suffA s n W hn hw u b hu θ P ht hp hc a L⟩

end GaussVanishing
