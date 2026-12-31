import BabaiDiameter.LogLog.BridgeRoad

/-! Matrix norm comparisons for translations of projected orbit errors. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable {d : ℕ} {G : Type} [Group G] (U : G →* (E d ≃ₗᵢ[ℝ] E d))

abbrev Mat (d : ℕ) := E d →L[ℝ] E d

def act (g : G) : Mat d := (U g).toContinuousLinearMap
def hs (A : Mat d) := √(hs2 A)

theorem hs_add (A B : Mat d) : hs (A+B) ≤ hs A + hs B := Path.hs_triangle _ _

theorem hs_neg (A : Mat d) : hs (-A) = hs A := by simp [hs,hs2]

theorem hs_flip (A B : Mat d) : hs (A-B) = hs (B-A) := by
  rw [←hs_neg,neg_sub]

theorem hs_dist (A B C : Mat d) : hs (A-B) ≤ hs (A-C)+hs (B-C) := by
  rw [hs_flip B C]
  exact (hs_add (A-C) (C-B)).trans' (by rw [sub_add_sub_cancel])

theorem act_mul (g h : G) : act U (g*h) = (act U g).comp (act U h) := by
  apply ContinuousLinearMap.ext
  exact Contract.act_mul U g h

theorem act_one : act U 1 = ContinuousLinearMap.id ℝ (E d) := by rw [act,map_one]; rfl

theorem hs_left (A : Mat d) (g : G) : hs ((act U g).comp A) = hs A := by
  have b (x : E d) : ‖(act U g).comp A x‖ = ‖A x‖ := (U g).norm_map _
  simp only [hs,hs2,b]

theorem hs_right_le (A : Mat d) (g : G) : hs (A.comp (act U g)) ≤ hs A := by
  apply sqrt_le_sqrt
  exact (hs2_right _ _).trans (mul_le_of_le_one_left (hs2_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (Contract.unit_op U g)))

theorem hs_right_bound (A : Mat d) (g : G) : hs A ≤ hs (A.comp (act U g)) := by
  have h := hs_right_le U (A.comp (act U g)) g⁻¹
  rwa [ContinuousLinearMap.comp_assoc,←act_mul,mul_inv_cancel,act_one,
    ContinuousLinearMap.comp_id] at h

theorem hs_diff (P : Mat d) (g h : G) :
    hs ((act U (g⁻¹*h)).comp P-P) = hs ((act U h).comp P-(act U g).comp P) := by
  rw [← hs_left U _ g,ContinuousLinearMap.comp_sub,
    ←ContinuousLinearMap.comp_assoc,←act_mul,mul_inv_cancel_left]

end Joint

end BabaiDiameter.LogLog.Bridge.Road
