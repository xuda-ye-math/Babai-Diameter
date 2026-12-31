import BabaiDiameter.LogLog.BridgeJoint

/-! Tables of conjugacy tests at the successive path centers. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

def radius (N : Scale) (i : ℕ) := N.R^(1/3-(i:ℝ))

def tol (N : Scale) (f : ℝ) (i : ℕ) := 10^i*√f/N.R^87

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

def table (i : ℕ) (F : Finset G) (c : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter fun y =>
    (∀ b, 2*i ≤ b → b < 2*N.m → p.err b y ≤ c*tol N f i) ∧
    ∀ a ∈ F, ‖U (a*y*a⁻¹) (p.z i)-p.z i‖ ≤ radius N i

theorem mem_table {i : ℕ} {F : Finset G} {c : ℝ} {y : G} :
    y ∈ p.table i F c ↔
    (∀ b, 2*i ≤ b → b < 2*N.m → p.err b y ≤ c*tol N f i) ∧
    ∀ a ∈ F, ‖U (a*y*a⁻¹) (p.z i)-p.z i‖ ≤ radius N i := by
  classical
  simp only [table,Finset.mem_filter,Finset.mem_univ,true_and]

theorem radius_pos (N : Scale) (i : ℕ) : 0 < radius N i := rpow_pos_of_pos N.Rp _

theorem tol_nonneg (N : Scale) (f : ℝ) (i : ℕ) : 0 ≤ tol N f i :=
  div_nonneg (mul_nonneg (by positivity) (sqrt_nonneg _)) (pow_nonneg N.Rp.le _)

theorem table_one (i : ℕ) (F : Finset G) {c : ℝ} (hc : 0 ≤ c) :
    1 ∈ p.table i F c := by
  refine p.mem_table.mpr ⟨fun b _ _ => ?_,fun a _ => ?_⟩
  · rw [p.err_one]
    exact mul_nonneg hc (tol_nonneg _ _ _)
  · rw [mul_one,mul_inv_cancel,map_one]
    change ‖p.z i-p.z i‖ ≤ _
    rw [sub_self,norm_zero]
    exact (radius_pos _ _).le

theorem table_inv {i : ℕ} {F : Finset G} {c : ℝ} {y : G} (h : y ∈ p.table i F c) :
    y⁻¹ ∈ p.table i F c := by
  obtain ⟨e,m⟩ := p.mem_table.mp h
  refine p.mem_table.mpr ⟨fun b hi hb => ?_,fun a ha => ?_⟩
  · rw [p.err_inv]
    exact e b hi hb
  · rw [show a*y⁻¹*a⁻¹ = (a*y*a⁻¹)⁻¹ by group,Joint.move_inv]
    exact m a ha

end BabaiDiameter.LogLog.Bridge.Road
