import BabaiDiameter.LogLog.QuantumSequentialDouble

/-! The two Lüders effects and the change they make to a fixed observable
when the sign is forgotten. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Sequential

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def positive (A : Matrix I I ℂ) := ((1/2:ℝ) • (1 + A)).sqrt
def negative (A : Matrix I I ℂ) := ((1/2:ℝ) • (1 - A)).sqrt

def disturbance (A T : Matrix I I ℂ) :=
  T - (positive A * T * positive A + negative A * T * negative A)

theorem pos_star (A : Matrix I I ℂ) : (positive A)ᴴ = positive A :=
  (posSemidef_sqrt _).isHermitian.eq

theorem neg_star (A : Matrix I I ℂ) : (negative A)ᴴ = negative A :=
  (posSemidef_sqrt _).isHermitian.eq

variable (a : A.IsHermitian ∧ A.opNorm ≤ 1)
include a

theorem squares :
    positive A * positive A = (1/2:ℝ) • (1+A) ∧
    negative A * negative A = (1/2:ℝ) • (1-A) := by
  have h := (a.1.opNorm_le_iff_le_smul_one zero_le_one).mp a.2
  rw [one_smul,Matrix.le_iff,Matrix.le_iff,sub_neg_eq_add] at h
  exact ⟨(h.2.smul (by norm_num : (0:ℝ) ≤ 1/2)).sqrt_mul_self,
    (h.1.smul (by norm_num : (0:ℝ) ≤ 1/2)).sqrt_mul_self⟩

theorem sum_squares : positive A * positive A + negative A * negative A = 1 := by
  rw [(squares a).1,(squares a).2]
  module

theorem diff_squares : positive A * positive A - negative A * negative A = A := by
  rw [(squares a).1,(squares a).2]
  module

theorem disturbance_twice (T : Matrix I I ℂ) :
    disturbance A T + disturbance A T =
      bracket (positive A) (bracket (positive A) T) + bracket (negative A) (bracket (negative A) T) := by
  have eq (K : Matrix I I ℂ) : bracket K (bracket K T) =
      K*K*T + T*(K*K) - (K*T*K+K*T*K) := by unfold bracket; noncomm_ring
  rw [eq,eq]
  have l := congrArg (fun B => B*T) (sum_squares a)
  have r := congrArg (fun B => T*B) (sum_squares a)
  rw [Matrix.add_mul,Matrix.one_mul] at l
  rw [Matrix.mul_add,Matrix.mul_one] at r
  unfold disturbance
  symm
  calc
    _ = (positive A * positive A * T + negative A * negative A * T) +
        (T * (positive A * positive A) + T * (negative A * negative A)) -
        ((positive A * T * positive A + negative A * T * negative A) +
        (positive A * T * positive A + negative A * T * negative A)) := by abel
    _ = _ := by rw [l,r]; abel

theorem disturbance_op (T : Matrix I I ℂ) :
    (disturbance A T).opNorm ≤ (Fintype.card I:ℝ) * (bracket A T).opNorm := by
  have p := double_bound (K:=positive A) (posSemidef_sqrt _) T
  have n := double_bound (K:=negative A) (posSemidef_sqrt _) T
  rw [(squares a).1,bracket.eq_def ((1/2:ℝ) • (1+A)),Matrix.smul_mul,Matrix.mul_smul,
    ← smul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    add_sub_add_left_eq_sub,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at p
  rw [(squares a).2,bracket.eq_def ((1/2:ℝ) • (1-A)),Matrix.smul_mul,Matrix.mul_smul,
    ← smul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    sub_sub_sub_cancel_left,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    opNorm_sub_comm (T*A)] at n
  have le := (opNorm_add_le _ _).trans (add_le_add p n)
  rw [← disturbance_twice a,← two_smul ℝ,opNorm_real_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at le
  unfold bracket
  linarith only [le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) (opNorm_nonneg (A*T-T*A))]

end Sequential
end BabaiDiameter.LogLog.Quantum
