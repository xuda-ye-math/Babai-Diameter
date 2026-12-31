import BabaiDiameter.LogLog.BridgeRoadMatrix

/-! Short-displacement tests at the start of a pair remain valid at both stages. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Road.Stages
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}

variable (s : Stages N U v)

def C (b : ℕ) := forward ((s.L b).map Step.data)

theorem near {i b : ℕ} (ib : 2*i ≤ b) (hb : b < 2*N.m) (g : G)
    (h : ‖U g (s.z i)-s.z i‖ ≤ N.R) : ‖U g (s.w b)-s.w b‖ ≤ N.R^(1.1:ℝ) :=
  (s.growth (2*i) b ib hb.le g).trans
    ((mul_le_mul_of_nonneg_left h N.growth_pos.le).trans N.grow_one)

theorem comm (large : N.J ≤ f) (i b : ℕ) (ib : 2*i ≤ b) (hb : b < 2*N.m)
    (g : G) (h : ‖U g (s.z i)-s.z i‖ ≤ N.R) :
    √(hs2 ((s.P b).comp (U g).toContinuousLinearMap-
      (U g).toContinuousLinearMap.comp (s.P b))) ≤ √f/N.R^250 :=
  ((s.stage b hb).comm g (s.near ib hb g h)).trans (N.root_increase large le_rfl)

theorem transfer (large : N.J ≤ f) {i b : ℕ} (ib : 2*i ≤ b) (hb : b < 2*N.m)
    (g : G) (h : ‖U g (s.z i)-s.z i‖ ≤ N.R)
    (col : √(hs2 ((U g).toContinuousLinearMap.comp (s.P b)-s.P b)) ≤ √f/N.R^84) :
    √(hs2 ((U g).toContinuousLinearMap.comp (s.C b)-s.C b)) ≤ √f/N.R^80 ∧
    √(hs2 ((s.C b).comp (U g).toContinuousLinearMap-s.C b)) ≤ √f/N.R^80 := by
  have a := s.stage b hb
  have k := matrix_transfer _ (s.C b) (s.P b) (Contract.unit_op U g)
  have op : ‖s.C b‖ ≤ N.growth := a.path.derivative_le a.budget
  have left := k.trans (add_le_add (mul_le_mul_of_nonneg_left a.residual
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul op col (sqrt_nonneg _) N.growth_pos.le))
  have right := matrix_right (U g).toContinuousLinearMap (s.C b)
  have c := a.path.intertwine_le a.budget g (s.near ib hb g h)
  exact ⟨left.trans ((le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _)
    (pow_nonneg N.Rp.le _))).trans (N.ready_room large)),
    right.trans ((add_le_add left c).trans (N.ready_room large))⟩

theorem ready (large : N.J ≤ f) {i : ℕ} (hi : i < N.m)
    {r : ℝ} (hr : r ≤ N.R^(0.335:ℝ)) (g : G) (h : ‖U g (s.z i)-s.z i‖ ≤ r)
    (col : ∀ b, 2*i ≤ b → b < 2*i+2 →
      √(hs2 ((U g).toContinuousLinearMap.comp (s.P b)-s.P b)) ≤ √f/N.R^84) :
    Ready U (s.z i) (s.C (2*i)) (s.C (2*i+1)) r (√f/N.R^80) g := by
  refine ⟨h,?_⟩
  intro T ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  have e := h.trans (N.radius_R hr)
  rcases ht with rfl|rfl
  · exact s.transfer large le_rfl (by omega) g e (col _ le_rfl (by omega))
  · exact s.transfer large (by omega) (by omega) g e (col _ (by omega) (by omega))

end Road.Stages

end BabaiDiameter.LogLog.Bridge
