import BabaiDiameter.Packing.Packets

/-! Logarithmic order after separating the nonalternating factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

variable [Fintype ι] [∀ i, Finite (T i)] {a : ι → ℕ}

theorem log_product (T : ι → Type*) [∀ i, Group (T i)] [∀ i, Finite (T i)] :
    log (Nat.card (∀ i, T i)) = ∑ i, log (Nat.card (T i)) := by
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem log_order (p : ∀ i, Packet (T i) (a i)) (nn : 0 ≤ U)
    (other : ∀ i, ¬ IsAlternatingCopy (T i) → log (Nat.card (T i)) ≤ U)
    (big : ∑ i, (a i:ℝ) ≤ R) :
    log (Nat.card (∀ i, T i)) ≤ Fintype.card ι * U + 10*(∑ i, (a i:ℝ))*log (10*R+1) := by
  have r : 0 ≤ R := (by positivity : 0 ≤ ∑ i, (a i:ℝ)).trans big
  have est (i) (_ : i ∈ univ) :
      log (Nat.card (T i)) ≤ U + 10*a i*log (10*R+1) := by
    rcases (p i).2 with h|h
    · have x : 0 ≤ log (10*R+1) := log_nonneg (by linarith)
      exact (other i h).trans (le_add_of_nonneg_right (by positivity))
    · have le := (single_le_sum (f:=fun j => (a j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)).trans big
      have t := log_le_log (by positivity : (0:ℝ) < 10*a i+1)
        (show 10*(a i:ℝ)+1 ≤ 10*R+1 by linarith)
      exact (h.trans (mul_le_mul_of_nonneg_left t (by positivity))).trans (le_add_of_nonneg_left nn)
  rw [log_product]
  apply (sum_le_sum (s:=univ) est).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_sum]

end BabaiDiameter.Expenses
