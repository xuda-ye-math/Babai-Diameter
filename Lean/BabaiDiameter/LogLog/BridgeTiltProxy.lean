import BabaiDiameter.LogLog.BridgeTiltDensity

/-! Vary a single center and compare the two unnormalized mixtures. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Tilting
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  (a : κ → ι → E d) {K τ : ℝ}

section
variable [DecidableEq κ]

def bump (τ : ℝ) (m : κ → E d) (j : κ) (h : E d) : κ → E d :=
  fun k => if k = j then m j + (τ/2) • h else m k

omit [Fintype ι] in
theorem sqDist_bump (tp : 0 < τ) (m : κ → E d) (j : κ) (h : E d) (i : ι) :
    sqDist a (bump τ m j h) i = sqDist a m i +
      ((τ/2)^2 * ‖h‖^2 - τ * ⟪h,a j i-m j⟫) := by
  have k (l : κ) : ‖a l i - bump τ m j h l‖^2 =
      ‖a l i-m l‖^2 + if l = j then (τ/2)^2 * ‖h‖^2 - τ * ⟪h,a j i-m j⟫ else 0 := by
    by_cases e : l = j
    · subst l
      rw [bump,ite_eq_left rfl,ite_eq_left rfl,←sub_sub,norm_sub_sq_real,inner_smul_right,
        real_inner_comm h,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ τ/2)]
      ring
    · simp [bump,e]
  simp only [sqDist,k,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype ι] in
theorem ratio (tp : 0 < τ) (m : κ → E d) (j : κ) (h : E d) (i : ι) :
    weight a τ m i * exp ⟪h,a j i-m j⟫ =
      exp (τ/2 * ‖h‖^2/2) * weight a τ (bump τ m j h) i := by
  rw [weight,weight,sqDist_bump a tp,← exp_add,← exp_add]
  congr 1
  field_simp
  ring

end

variable [Nonempty ι]

theorem proxy (tp : 0 < τ) {m : κ → E d} (best : ∀ y, total a τ y ≤ total a τ m) (j : κ) :
    Proxy (law a τ m) (fun i => a j i-m j) (τ/2) := by
  classical
  intro h
  rw [Law.ex_eq_sum_mass]
  simp only [mass,div_mul_eq_mul_div,ratio a tp,← Finset.sum_div,← Finset.mul_sum]
  rw [div_le_iff₀ (total_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (best (bump τ m j h)) (exp_nonneg _)

end Tilting

end BabaiDiameter.LogLog.Bridge
