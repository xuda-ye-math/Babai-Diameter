import BabaiDiameter.LogLog.GaussFlowGain

/-! Telescope along a finite partition of the rotation from the standard law. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem partition (F : ℝ → ℝ) {u b C : ℝ} (up : 0 < u) (bp : 0 < b)
    (inc : ∀ θ h : ℝ, 0 ≤ h → h ≤ u → F θ - F (θ-h) ≤ h*C) :
    F b - F 0 ≤ b*C := by
  obtain ⟨n,fit⟩ := exists_nat_ge (b/u)
  have np : 0 < (n:ℝ) := (div_pos bp up).trans_le fit
  let h := b/n
  have hp : 0 ≤ h := (div_pos bp np).le
  have step : h ≤ u := (div_le_iff₀' np).mpr ((div_le_iff₀ up).mp fit)
  have bound (k : ℕ) : F (k*h) - F 0 ≤ (k*h)*C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have j := inc (k*h+h) h hp step
      rw [add_sub_cancel_right] at j
      linarith only [ih,j]
  have r := bound n
  rwa [show (n:ℝ)*h=b from mul_div_cancel₀ _ np.ne'] at r

omit [Fintype Λ] in
theorem objective_zero : objective μ A 0 = 0 := by
  have ll_one (z : E I) : ll (1 : Matrix I I ℂ) z = 0 := by
    simp [ll,applyM]
  rw [objective,path_zero]
  simp [like,ll_one,obs]

omit [Fintype Λ] in
theorem objective_end :
    objective μ A (π/2) = obs μ A (fun z => log (like μ A z)) := by
  rw [objective,path_end]

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s

theorem total_bound
    (small : obs μ A (fun z => (bias μ A z).frobeniusNorm^2) ≤ (Fintype.card I:ℝ)/K^18) :
    obs μ A (fun z => log (like μ A z)) ≤ (Fintype.card I:ℝ)/K^2 := by
  have kp := s.Kp
  have main := partition (objective μ A) (by positivity : 0 < 1/K^10)
    (by positivity : 0 < π/2) (fun θ _ hp step => s.increment μ small θ hp step)
  rw [objective_zero,sub_zero,objective_end] at main
  apply main.trans
  have b : π/2*8 ≤ K := by linarith only [pi_lt_four,s.Kbig]
  have h := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (Fintype.card I))
  rw [←mul_div_assoc,←mul_assoc]
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ K^3)).trans_eq (by field_simp)

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
