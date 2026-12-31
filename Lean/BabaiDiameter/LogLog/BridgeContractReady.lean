import BabaiDiameter.LogLog.BridgeExpansion
import BabaiDiameter.LogLog.BridgeColumnPick

/-! Admissible group elements at two consecutive differentials. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] {d : ℕ}

def Ready (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (C D : E d →L[ℝ] E d)
    (r ε : ℝ) (g : G) : Prop :=
  ‖U g v-v‖ ≤ r ∧ ∀ T ∈ [C,D],
    √(hs2 ((U g).toContinuousLinearMap.comp T-T)) ≤ ε ∧
    √(hs2 (T.comp (U g).toContinuousLinearMap-T)) ≤ ε

namespace Ready
variable {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {C D : E d →L[ℝ] E d}
  {r ε : ℝ} {g : G} (h : Ready U v C D r ε g)
include h

theorem left : √(hs2 ((U g).toContinuousLinearMap.comp C-C)) ≤ ε :=
  (h.2 C (by simp)).1

theorem right : √(hs2 (C.comp (U g).toContinuousLinearMap-C)) ≤ ε :=
  (h.2 C (by simp)).2

theorem last : √(hs2 (D.comp (U g).toContinuousLinearMap-D)) ≤ ε :=
  (h.2 D (by simp)).2

end Ready

namespace Contract

def rot (u : G) := MulAut.conj u

def twist (u x y : G) := rot u (y⁻¹*x*y)

theorem twist_eq (u x y : G) : twist u x y = (rot u y)⁻¹*rot u x*rot u y := by
  rw [twist,map_mul,map_mul,map_inv]

def δ (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (g : G) := U g v-v

variable (U : G →* (E d ≃ₗᵢ[ℝ] E d))

theorem act_mul (g h : G) (x : E d) : U (g*h) x = U g (U h x) := by rw [map_mul]; rfl
theorem act_inv (g : G) (x : E d) : U g⁻¹ (U g x) = x := by
  rw [← act_mul,inv_mul_cancel,map_one]
  rfl

theorem δ_mul (v : E d) (g h : G) : δ U v (g*h) = δ U v g + U g (δ U v h) := by
  unfold δ
  rw [act_mul,map_sub]
  abel

theorem δ_mul_le (v : E d) (g h : G) : ‖δ U v (g*h)‖ ≤ ‖δ U v g‖ + ‖δ U v h‖ := by
  rw [δ_mul]
  exact (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem δ_diff (v : E d) (g h : G) : ‖δ U v (g⁻¹*h)‖ = ‖δ U v h - δ U v g‖ := by
  rw [δ,δ,δ,act_mul,sub_sub_sub_cancel_right]
  exact (congrArg norm (by rw [map_sub,act_inv] :
    U g⁻¹ (U h v-U g v) = U g⁻¹ (U h v)-v)).symm.trans (LinearIsometryEquiv.norm_map _ _)

theorem δ_pair (z : E d) (u x y t : G) :
    ‖U (u*((t⁻¹*x*t)⁻¹*(y⁻¹*x*y))*u⁻¹) z-z‖ =
      ‖δ U z (twist u x y) - δ U z (twist u x t)‖ := by
  change ‖δ U z (rot u ((t⁻¹*x*t)⁻¹*(y⁻¹*x*y)))‖ = _
  rw [map_mul,map_inv,δ_diff]
  rfl

end Contract

end BabaiDiameter.LogLog.Bridge
