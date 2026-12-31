import BabaiDiameter.Walk.Tail
import BabaiDiameter.Energy.Comparison

/-! The upper bound at the zero center, and the uniform lower bound from
short conjugators. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R b : ℝ} {A S : Finset G} {v : G → ℝ}

theorem ex_exception {α : Type*} (ν : Law α) {f : α → ℝ} {C M : ℝ}
    (p : α → Prop) (nn : 0 ≤ C) (small : ∀ x, ¬p x → f x ≤ C) (all : ∀ x, f x ≤ M) :
    ν.ex f ≤ C + M * ν.pr p := by
  classical
  rw [Law.pr_eq,← Law.ex_const_mul]
  calc
    _ ≤ ν.ex (fun x => C + M * if p x then 1 else 0) := by
      apply ν.ex_mono
      intro x
      split
      · rw [mul_one]; exact (all x).trans (le_add_of_nonneg_left nn)
      · next h => rw [mul_zero,add_zero]; exact small x h
    _ = _ := by rw [Law.ex_add,Law.ex_const]

theorem displacement_trivial (v : G → ℝ) (x : G) : displacement v x ≤ 2 * l2Norm v := by
  have t := l2Norm_sub_le (v ∘ Equiv.mulLeft x⁻¹) v
  rw [l2Norm_comp_equiv,← two_mul] at t
  exact t

theorem Regime.short_conjugate_length (h : Regime k X) :
    2 * (walkScale k X * X^12) + radiusScale k X^2 ≤ 3 * radiusScale k X^201 := by
  let Q := radiusScale k X
  have qp : 1 ≤ Q := by unfold Q; linarith [h.scale_large]
  have step := mul_le_mul_of_nonneg_left (h.dominates_fixed (show 12 ≤ 10^20 by norm_num))
    (show 0 ≤ walkScale k X by linarith [h.walkScale_large])
  rw [walkScale_eq, ← pow_succ] at step
  rw [walkScale_eq]
  change 2 * (Q^200 * X^12) + Q^2 ≤ 3 * Q^201
  change Q^200 * X^12 ≤ Q^201 at step
  linarith only [step, pow_le_pow_right₀ qp (by decide : 2 ≤ 201)]

end BabaiDiameter
