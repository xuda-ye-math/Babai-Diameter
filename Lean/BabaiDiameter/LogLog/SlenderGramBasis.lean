import BabaiDiameter.LogLog.SlenderGramProjection

/-! Apply the weighted compression in a common eigenbasis of the commuting table. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

open Conj

theorem table {G : Type} [Group G] (U : G →* Matrix I I ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (hp : IsStarProjection P)
    (st : Quantum.State ρ) (supp : P*ρ=ρ) (Y : Finset G)
    (comm : ∀ y ∈ Y, ∀ z ∈ Y, Commute y z) :
    ∃ D : Matrix Y Y ℂ, (D.rank:ℝ) ≤ 2*P.rank ∧ ∀ y z : Y,
      ‖trace (ρ*U (y.val⁻¹*z.val)) - D y z‖ ≤
        √ρ.opNorm * (2*(U z.val*P-P*U z.val).frobeniusNorm) := by
  obtain ⟨V,hv,diag⟩ := simultaneous uni Y comm
  have iso : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
  obtain ⟨w,uw,e⟩ := phases (rotated_unit hv uni) Y diag
  let u := fun (y : Y) i => w i y.val
  have h (y : Y) : diagonal (u y) = turn V (U y.val) := (e _ y.property).symm
  have pp : IsStarProjection (turn V P) :=
    ⟨(turn_mul hv P P).trans (congrArg _ hp.mul_self),
     (turn_adj P).trans (congrArg _ hp.conjTranspose_eq)⟩
  have st' : Quantum.State (turn V ρ) := st.conj hv
  have sup : turn V P * turn V ρ = turn V ρ := (turn_mul hv _ _).trans (congrArg _ supp)
  obtain ⟨D,r,err⟩ := compress pp st' sup u (fun y i => uw i y.val)
  refine ⟨D,r.trans ?_,?_⟩
  · have rank : (turn V P).rank ≤ P.rank :=
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rank) (by norm_num)
  · intro y z
    have c := err y z
    rw [h,h,turn_adj,Quantum.Plateau.unit_inv uni,turn_mul hv,← map_mul,
      turn_mul hv,turn_mul hv,turn_mul hv,turn_sub] at c
    unfold turn at c
    rw [opNorm_isometry_conj iso,frobeniusNorm_isometry_conj iso,trace_mul_cycle,iso,
      Matrix.one_mul] at c
    exact c

end Slender

end BabaiDiameter.LogLog.Packing
