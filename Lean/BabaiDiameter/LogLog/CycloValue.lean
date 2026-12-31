import BabaiDiameter.LogLog.CycloLarger

/-! A uniform denominator independent of the primitive root. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset
variable {R : Type*} [CommRing R] [IsDomain R] {z : R} {n h D : ℕ}

theorem derivative_dvd (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    eval z (derivative (cyclotomic n R)) ∣ (n:R) := by
  obtain ⟨q,hq⟩ := cyclotomic.dvd_X_pow_sub_one n R
  have step := congrArg (fun p => eval z (derivative p)) hq
  have zero : eval z (cyclotomic n R) = 0 := hz.isRoot_cyclotomic hn
  rw [derivative_sub,derivative_one,sub_zero,derivative_X_pow,derivative_mul,eval_add,
    eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_mul,zero,zero_mul,add_zero] at step
  use eval z q * z
  rw [← mul_assoc,← step,mul_assoc,← pow_succ,Nat.sub_add_cancel hn,hz.pow_eq_one,mul_one]

theorem remaining_product (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {s : Finset ℕ} (idx : ∀ a ∈ s, 0 < a ∧ a ≠ n) {k : ℕ → ℕ}
    (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    (∏ a ∈ s, eval z (cyclotomic a R) ^ (k a)) ∣ (n:R)^(2*h) * (h.factorial:R) := by
  let f := fun a => eval z (cyclotomic a R) ^ (k a)
  let t := s.filter (fun a => ¬a ∣ n)
  have small : (∏ a ∈ s with a ∣ n, f a) ∣ (n:R) ^ (2*h) := by
    apply smaller_product hn hz
    · intro a ha
      obtain ⟨am,d⟩ := mem_filter.mp ha
      exact ⟨d,(idx a am).2⟩
    · exact fun a ha => bounds a (mem_filter.mp ha).1
  have large : (∏ a ∈ t with n ∣ a, f a) ∣ (h.factorial:R) := by
    apply larger_product hn hz
    · intro a ha
      obtain ⟨am,d⟩ := mem_filter.mp ha
      obtain ⟨ap,ne⟩ := idx a (mem_filter.mp am).1
      exact ⟨ap,d,ne⟩
    · exact fun a ha => bounds a (mem_filter.mp (mem_filter.mp ha).1).1
  have other : (∏ a ∈ t with ¬n ∣ a, f a) ∣ (1:R) := by
    rw [← prod_const_one (s := t.filter (fun a => ¬n ∣ a))]
    apply prod_dvd_prod_of_dvd
    intro a ha
    obtain ⟨am,nd⟩ := mem_filter.mp ha
    obtain ⟨mem,d⟩ := mem_filter.mp am
    exact ((eval_unit (idx a mem).1 hn hz d nd).pow (k a)).dvd
  have big := mul_dvd_mul large other
  rw [mul_one,prod_filter_mul_prod_filter_not] at big
  have all := mul_dvd_mul small big
  unfold t at all
  rw [prod_filter_mul_prod_filter_not] at all
  exact all

def cost (n h : ℕ) := n ^ (h-1) * (n ^ (2*h) * h.factorial)

theorem cost_pos (hn : 0 < n) (h : ℕ) : 1 ≤ cost n h := by
  unfold cost
  have := Nat.factorial_pos h
  exact Nat.succ_le_of_lt (by positivity)

theorem cost_bound (D2 : 2 ≤ D) (nle : n ≤ 2*D^2) (hle : h ≤ D) : cost n h ≤ D^(30*h) := by
  have n3 : n ≤ D^3 := by rw [pow_succ']; exact nle.trans (Nat.mul_le_mul_right _ D2)
  have f := (Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hle h)
  unfold cost
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left n3 _) (Nat.mul_le_mul (Nat.pow_le_pow_left n3 _) f)).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem value_divides (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {s : Finset ℕ} (idx : ∀ a ∈ s, 0 < a ∧ a ≠ n) {k : ℕ → ℕ}
    (bounds : ∀ a ∈ s, a*k a ≤ n*h) :
    eval z (derivative (cyclotomic n R) ^ (h-1) * (∏ a ∈ s, cyclotomic a R ^ (k a))) ∣
      (cost n h:R) := by
  unfold cost
  rw [eval_mul,eval_pow,eval_prod]
  simp only [eval_pow,Nat.cast_mul,Nat.cast_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (derivative_dvd hn hz) _)
    (remaining_product hn hz idx bounds)

end BabaiDiameter.LogLog.Cyclo
