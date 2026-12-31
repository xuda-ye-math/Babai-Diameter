import BabaiDiameter.LogLog.QuantumSequentialScore

/-! Scalar sums over histories. Left multiplication appends a step,
right multiplication prepends a step. Independent sampling makes the
two operations commute. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I Z : Type} [Fintype I] [DecidableEq I] (μ : Law Z) (A T : Z → Matrix I I ℂ)

def left (F : Matrix I I ℂ → ℝ) (H : Matrix I I ℂ) :=
  μ.ex (fun z => F (positive (A z) * H) + F (negative (A z) * H))

def right (F : Matrix I I ℂ → ℝ) (H : Matrix I I ℂ) :=
  μ.ex (fun z => F (H * positive (A z)) + F (H * negative (A z)))

def walk (n : ℕ) (F : Matrix I I ℂ → ℝ) := ((left μ A)^[n] F) 1

variable (F G : Matrix I I ℂ → ℝ)

theorem commute : Function.Commute (left μ A) (right μ A) := by
  intro F
  funext H
  unfold left right
  simp only [← Law.ex_add,Matrix.mul_assoc]
  rw [Law.ex_comm]
  apply μ.ex_congr_support
  intro z _
  apply μ.ex_congr_support
  intro y _
  ring

theorem walk_zero : walk μ A 0 F = F 1 := rfl

theorem walk_left (n : ℕ) : walk μ A (n+1) F = walk μ A n (left μ A F) := by
  rw [walk,Function.iterate_succ_apply,walk]

theorem walk_right (n : ℕ) : walk μ A (n+1) F = walk μ A n (right μ A F) := by
  have eq (G : Matrix I I ℂ → ℝ) : left μ A G 1 = right μ A G 1 := by
    simp only [left,right,Matrix.mul_one,Matrix.one_mul]
  rw [walk,Function.iterate_succ_apply',eq,((commute μ A).symm.iterate_right n) F,walk]

theorem walk_mono (n : ℕ) : Monotone (walk μ A n) := by
  have l : Monotone (left μ A) := by
    intro F G le H
    exact μ.ex_mono_support (fun z _ => add_le_add (le _) (le _))
  intro F G h
  exact (l.iterate n) h 1

theorem walk_sub (n : ℕ) : walk μ A n (F-G) = walk μ A n F - walk μ A n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    have eq : left μ A (F-G) = left μ A F - left μ A G := by
      funext H
      simp only [Pi.sub_apply,left,Law.ex_add,Law.ex_sub]
      ring
    rw [walk_left,eq,ih,walk_left,walk_left]

theorem walk_add (n : ℕ) : walk μ A n (F+G) = walk μ A n F + walk μ A n G := by
  have h := walk_sub μ A (F+G) G n
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem walk_smul (n : ℕ) (t : ℝ) : walk μ A n (t • F) = t * walk μ A n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have eq : left μ A (t • F) = t • left μ A F := by
      funext H
      simp only [Pi.smul_apply,left,smul_eq_mul,← mul_add,Law.ex_const_mul]
    rw [walk_left,eq,ih,walk_left]

theorem walk_mass (sa : ∀ z ∈ μ.support, (A z).IsHermitian ∧ (A z).opNorm ≤ 1) (n : ℕ) :
    walk μ A n mass = (Fintype.card I:ℝ) := by
  induction n with
  | zero => exact mass_one
  | succ n ih =>
    have eq : left μ A mass = mass := by
      funext H
      exact (μ.ex_congr_support (fun z hz => mass_add (sa z hz) H)).trans (μ.ex_const _)
    rw [walk_left,eq,ih]

theorem walk_potential_nonneg (n : ℕ) : 0 ≤ walk μ A n potential := by
  have f : (0:ℝ) • (mass : Matrix I I ℂ → ℝ) ≤ potential := by
    intro H
    rw [Pi.smul_apply,smul_eq_mul,zero_mul]
    exact (cost_bounds (gram_pos H)).1
  have h := walk_mono μ A n f
  rwa [walk_smul,zero_mul] at h

end Sequential
end BabaiDiameter.LogLog.Quantum
