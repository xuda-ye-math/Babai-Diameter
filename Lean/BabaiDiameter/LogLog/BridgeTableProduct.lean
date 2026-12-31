import BabaiDiameter.LogLog.BridgeTableShift

/-! Test every product of a permanent conjugator and a temporary one. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open scoped Classical Pointwise
open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

variable {i : ℕ} {F D : Finset G}

theorem temp_short (one : 1 ∈ F) {g : G}
    (hg : g ∈ ball (p.table i F 1) N.growth) :
    ‖U g (p.z i)-p.z i‖ ≤ N.growth*radius N i := by
  have b := p.word_test N.growth_pos.le one hg
  rwa [one_mul,inv_one,mul_one] at b

theorem product_short (hi : i ≤ N.m) (one : 1 ∈ F)
    (fo : ∀ a ∈ F, ‖U a v-v‖ ≤ N.growth) {a g : G}
    (ha : a ∈ F) (hg : g ∈ ball (p.table i F 1) N.growth) :
    ‖U (a*g) (p.z i)-p.z i‖ ≤ N.R := by
  have l := p.lip 0 i (Nat.zero_le _) hi a
  rw [p.start] at l
  have e : ‖U a (p.z i)-p.z i‖ ≤ N.growth^2 := by
    rw [sq]
    exact l.trans (mul_le_mul_of_nonneg_left (fo _ ha) N.growth_pos.le)
  exact (Contract.δ_mul_le U _ _ _).trans
    ((add_le_add e (p.temp_short one hg)).trans (growth_space N i))

theorem product_move {a g y : G} (ha : a ∈ F)
    (hg : g ∈ ball (p.table i F 1) N.growth) (hy : y ∈ p.table i F 1) :
    ‖U ((a*g)*y*(a*g)⁻¹) (p.z i)-p.z i‖ ≤ trial N i := by
  rw [show a*g*y*(a*g)⁻¹ = (a*g*a⁻¹)*(a*y*a⁻¹)*(a*g*a⁻¹)⁻¹ by group]
  have t := p.word_test N.growth_pos.le ha hg
  apply (Joint.norm_conj _ _ _ _).trans
  rw [trial]
  linarith only [t,(p.mem_table.mp hy).2 a ha]

theorem product_test (fp : 0 < f) (tm : (10:ℝ)^N.m ≤ N.R)
    (hi : i < N.m) (one : 1 ∈ F) (fo : ∀ a ∈ F, ‖U a v-v‖ ≤ N.growth)
    (sub : D ⊆ ball (p.table i F 1) N.growth)
    {u y : G} (hu : u ∈ F*D) (hy : y ∈ p.table i F 1) :
    ‖U (u*y*u⁻¹) (p.z i)-p.z i‖ ≤ trial N i ∧
    ∀ b, 2*i ≤ b → b < 2*i+2 →
      √(hs2 ((U (u*y*u⁻¹)).toContinuousLinearMap.comp (p.P b)-p.P b)) ≤ √f/N.R^84 := by
  obtain ⟨a,ha,g,hg,rfl⟩ := Finset.mem_mul.mp hu
  refine ⟨p.product_move ha (sub hg) hy,?_⟩
  intro b ib bi
  have k := p.err_conj i b ib (by omega) (a*g) y (p.product_short hi.le one fo ha (sub hg))
  have e := (p.mem_table.mp hy).1 b ib (by omega)
  rw [one_mul] at e
  exact k.trans ((add_le_add e le_rfl).trans (tol_test N fp tm hi.le))

end BabaiDiameter.LogLog.Bridge.Road
