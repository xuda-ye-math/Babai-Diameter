import BabaiDiameter.LogLog.BridgeContractPrune

/-! Conjugation transports an increment to the inverse image of a fixed column. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G : Type} [Group G] {d : ℕ} (U : G →* (E d ≃ₗᵢ[ℝ] E d))

theorem delta_add (w A : E d) (g : G) : δ U (w+A) g = δ U w g + δ U A g := by
  unfold δ
  rw [map_add]
  abel

theorem delta_sub (w A : E d) (g : G) : δ U (w-A) g = δ U w g - δ U A g := by
  unfold δ
  rw [map_sub]
  abel

theorem delta_norm (y : E d) (g : G) : ‖δ U y g‖ ≤ 2*‖y‖ :=
  (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,two_mul])

theorem delta_twist (w : E d) (g c : G) : δ U w (c⁻¹*g*c) = U c⁻¹ (δ U (U c w) g) := by
  rw [δ,δ,act_mul,act_mul,map_sub,act_inv]

theorem twist_size (w : E d) (g c : G) :
    ‖δ U w (c⁻¹*g*c)‖ ≤ ‖δ U w g‖ + 2*‖δ U w c‖ := by
  rw [delta_twist,LinearIsometryEquiv.norm_map]
  have k := delta_add U w (δ U w c) g
  rw [show w+δ U w c = U c w by rw [δ,add_sub_cancel]] at k
  rw [k]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (delta_norm U _ _))

theorem difference (w A : E d) (g c : G) :
    ‖δ U w (c⁻¹*g*c)-U c⁻¹ (δ U (w+A) g)‖ = ‖δ U (δ U w c-A) g‖ := by
  rw [delta_twist,←map_sub,LinearIsometryEquiv.norm_map,←delta_sub,←sub_sub]
  rfl

theorem decompose (w A : E d) (g c : G) (C : E d →L[ℝ] E d) (b : E d) (r : ℝ) :
    ‖δ U w (c⁻¹*g*c)-U c⁻¹ (δ U (w+A) g)‖ ≤
      ‖r • (((U g).toContinuousLinearMap.comp C-C) b)‖ + ‖δ U (δ U w c-A-r • C b) g‖ := by
  rw [difference,delta_sub (A := r • C b)]
  have eq : δ U (r • C b) g = r • (((U g).toContinuousLinearMap.comp C-C) b) := by
    rw [δ,map_smul,sub_apply,ContinuousLinearMap.comp_apply,smul_sub]
    rfl
  rw [eq]
  exact (norm_add_le _ _).trans' (by rw [add_sub_cancel])

end Contract

end BabaiDiameter.LogLog.Bridge
