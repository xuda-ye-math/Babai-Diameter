import BabaiDiameter.LogLog.BridgeJointMatrix

/-! Projection errors under inversion, products and short conjugations. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable {d : ℕ} {G : Type} [Group G] (U : G →* (E d ≃ₗᵢ[ℝ] E d))

theorem conjugate_matrix (P Q : Mat d) (g y : G) {r : ℝ}
    (k : hs (P.comp (act U g)-(act U g).comp P) ≤ r)
    (j : hs (Q.comp (act U g)-(act U g).comp Q) ≤ r) :
    hs ((act U (g*y*g⁻¹)).comp P-Q) ≤ hs ((act U y).comp P-Q) + 2*r := by
  let A := (act U (g*y*g⁻¹)).comp (P.comp (act U g)-(act U g).comp P)
  let B := (act U g).comp ((act U y).comp P-Q)
  let C := (act U g).comp Q-Q.comp (act U g)
  have e : ((act U (g*y*g⁻¹)).comp P-Q).comp (act U g) = A+B+C := by
    unfold A B C
    simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
      ←ContinuousLinearMap.comp_assoc,← act_mul,inv_mul_cancel_right]
    abel
  have a : hs A ≤ r := by rw [show hs A = _ from hs_left U _ _]; exact k
  have b : hs B = hs ((act U y).comp P-Q) := hs_left _ _ _
  have c : hs C ≤ r := (hs_flip _ _).trans_le j
  apply (hs_right_bound U _ g).trans
  rw [e]
  linarith only [a,b,c,hs_add (A+B) C,hs_add A B]

end Joint

open Joint
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}

variable (p : Road N U v f)

def err (b : ℕ) (g : G) := √(hs2 ((U g).toContinuousLinearMap.comp (p.P b)-p.P b))

theorem err_one (b : ℕ) : p.err b 1 = 0 := by
  change hs ((act U 1).comp (p.P b)-p.P b) = 0
  rw [act_one,ContinuousLinearMap.id_comp,sub_self]
  simp [hs,hs2]

theorem err_diff (b : ℕ) (g h : G) :
    p.err b (g⁻¹*h) = hs ((act U h).comp (p.P b)-(act U g).comp (p.P b)) :=
  hs_diff U _ _ _

theorem err_inv (b : ℕ) (g : G) : p.err b g⁻¹ = p.err b g := by
  rw [←mul_one g⁻¹,p.err_diff,act_one,ContinuousLinearMap.id_comp,hs_flip]
  rfl

theorem err_mul (b : ℕ) (g h : G) : p.err b (g*h) ≤ p.err b g + p.err b h := by
  have k := p.err_diff b g⁻¹ h
  rw [inv_inv] at k
  rw [k,add_comm,← p.err_inv b g]
  exact hs_dist _ _ (p.P b)

theorem err_conj (i b : ℕ) (le : 2*i ≤ b) (hi : b < 2*N.m) (g y : G)
    (short : ‖U g (p.z i)-p.z i‖ ≤ N.R) :
    p.err b (g*y*g⁻¹) ≤ p.err b y + 2*(√f/N.R^250) :=
  conjugate_matrix U _ _ g y (p.comm i b le hi g short) (p.comm i b le hi g short)

end BabaiDiameter.LogLog.Bridge.Road
