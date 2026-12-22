import Lemmas.LiftSum
import Lemmas.Blocks

namespace GaussVanishing
open Finset

theorem fibre_add (a : ℤ) (l r : ℕ) (f : ℤ → ℤ) (V : ℤ → ℂ) (h : ℕ) (x : ℤ) :
    fibre (interval a (l+r)) f V h x =
      fibre (interval a l) f V h x + fibre (interval (a+l) r) f V h x := by
  unfold fibre
  simp_rw [sum_filter]
  exact interval_add _ _ _ _

theorem fibre_block (a : ℤ) (L : ℕ) (f : ℤ → ℤ) (V : ℤ → ℂ)
    (h T P : ℕ) (z : ℂ) (hz : z^P = 1) (hne : z ≠ 1)
    (hs : ∀ k : ℤ, V (k+T) = z*V k)
    (hr : ∀ k : ℤ, (h : ℤ) ∣ f (k+T) - f k) (hd : P*T ∣ L) (x : ℤ) :
    fibre (interval a L) f V h x = 0 := by
  unfold fibre
  rw [sum_filter]
  refine block_zero _ T P z hz hne ?_ a L hd
  intro k
  have he : (h : ℤ) ∣ f (k+T)-x ↔ (h : ℤ) ∣ f k-x := by
    rw [show f (k+T)-x = f (k+T)-f k + (f k-x) by ring, dvd_add_right (hr k)]
  simp only [he,hs,mul_ite,mul_zero]

theorem short_fibre_zero (a : ℤ) (l p h m : ℕ) (hp : 3 ≤ p) (hl : l < p)
    (hm : 0 < m) (f : ℤ → ℤ) (V : ℤ → ℂ) (hv : ∀ k : ℤ, V k ^ m = 1)
    (x : ℤ) (hr : ∀ k : ℤ, (h : ℤ) ∣ f k-f x → (p : ℤ) ∣ k-x ∨ (p : ℤ) ∣ k+x)
    (s : Finset ℤ)
    (he : (p : ℂ) * (∑ k ∈ s, V k) = fibre (interval a l) f V h (f x) ∨
      (p : ℂ) * (∑ k ∈ s, V k) = -fibre (interval a l) f V h (f x)) :
    fibre (interval a l) f V h (f x) = 0 := by
  let t := (interval a l).filter fun k => (h : ℤ) ∣ f k - f x
  have ht : t.card ≤ 2 := pair_card a l p hl x t (filter_subset _ _)
    fun k hk => hr k (mem_filter.mp hk).2
  have hs : (∑ k ∈ s, V k) = 0 := by
    rcases he with he|he
    · exact small_sum s t V V m p hm hp ht (fun i _ => hv i) (fun i _ => hv i) he
    · refine small_sum s t V (fun k => -V k) (2*m) p (by omega) hp ht ?_ ?_ ?_
      · intro i _
        rw [Nat.mul_comm, pow_mul, hv, one_pow]
      · intro i _
        rw [Even.neg_pow (even_two_mul m), Nat.mul_comm, pow_mul, hv, one_pow]
      · rw [sum_neg_distrib]
        exact he
  simpa [hs,eq_comm] using he

theorem align_length (a A : ℤ) (L l p h m : ℕ) (hp : 3 ≤ p) (ho : Odd p)
    (ha : a ≤ p*A) (ha' : p*A < a+p) (hb : a+L ≤ p*(A+l)) (hb' : p*(A+l) < a+L+p)
    (hm : 0 < m) (f : ℤ → ℤ) (V : ℤ → ℂ) (hv : ∀ k : ℤ, V k ^ m = 1)
    (hn : ∀ k : ℤ, V k ≠ 0) (hne : ∀ k : ℤ, V k + V (k+1) ≠ 0)
    (hr : ∀ x k : ℤ, (h : ℤ) ∣ f k-f x → (p : ℤ) ∣ k-x ∨ (p : ℤ) ∣ k+x)
    (he : ∀ x : ℤ, fibre (interval a L) f V h x =
      (p : ℂ) * fibre (interval a L) f V (h*p) x)
    (halign : ∀ x : ℤ, fibre (interval a (p*l)) f V h x = 0) :
    L = p*l := by
  let r := min L (p*l)
  let t := max L (p*l) - r
  have hmax : max L (p*l) = r+t := by unfold t r; omega
  have low : (p : ℤ)*(A+l) < a+r+p := by
    unfold r
    rw [Nat.cast_min, Nat.cast_mul, mul_add] at *
    omega
  have high : a+r+t ≤ (p : ℤ)*(A+l) := by
    rw [add_assoc, ← Nat.cast_add, ← hmax, Nat.cast_max, Nat.cast_mul, mul_add]
    rw [mul_add] at hb
    omega
  have ht : t < p := by omega
  have hempty : t = 0 := by
    refine tail_empty V (a+r) ((p : ℤ)*(A+l)-p) t p ht ho
      (dvd_sub (dvd_mul_right _ _) (dvd_refl _)) ?_ hn hne ?_
    · intro x hx
      rw [mem_interval] at hx
      omega
    intro x _
    refine ⟨(interval (a+r) t).filter fun k => (h : ℤ) ∣ f k - f x, filter_subset _ _,
      mem_filter.mpr ⟨by assumption, by simp⟩, fun k hk => hr x k (mem_filter.mp hk).2, ?_⟩
    refine short_fibre_zero (a+r) t p h m hp ht hm f V hv x (hr x)
      ((interval a L).filter fun k => ((h*p : ℕ) : ℤ) ∣ f k - f x) ?_
    change (p : ℂ) * fibre (interval a L) f V (h*p) (f x) = _ ∨
      (p : ℂ) * fibre (interval a L) f V (h*p) (f x) = _
    rw [← he]
    rcases le_total (p*l) L with he'|he'
    · left
      have hr' : r = p*l := min_eq_right he'
      have ha'' := fibre_add a r t f V h (f x)
      rw [← hmax, max_eq_left he', hr', halign, zero_add] at ha''
      rwa [hr']
    · right
      have hr' : r = L := min_eq_left he'
      have ha'' := fibre_add a r t f V h (f x)
      rw [← hmax, max_eq_right he', halign, hr'] at ha''
      rw [hr']
      exact eq_neg_of_add_eq_zero_left ha''.symm
  omega

end GaussVanishing
