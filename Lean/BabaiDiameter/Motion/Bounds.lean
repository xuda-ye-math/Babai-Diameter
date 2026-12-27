import BabaiDiameter.Motion.Iterate

/-! Movement and coefficient bounds from simultaneous noncommutation. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace BabaiDiameter.Motion
open Matrix Real Balance
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω S : Finset G} {M : G → Matrix I I ℂ} {ε r : ℝ} {n m : ℕ} {V : BallSystem G}

structure Movement (S : Finset G) (M : G → Matrix I I ℂ) : Prop where
  gap : minCoeff M S ≤ 1-gapMargin
  move : ∀ x ∈ S, x ≠ 1 → log S.card ≤ 10^210*(M x-1).frobeniusNorm^4

namespace Iteration
variable (a : Iteration V n m r Ω ε M) (sub : S ⊆ V.sets r)
    (diff : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ V.sets r)
include a sub diff

theorem no_failure {w : G} (hw : w ∈ S) (nw : w ≠ 1) : ¬ Failure S M w := by
  intro f
  obtain ⟨v,hv,nv,_,le⟩ := a.run (Finset.card_pos.mpr ⟨_,hw⟩) sub diff (sub hw) nw f m le_rfl
  have floor := a.sep _ (a.domain hv) nv 1 norm_one
  rw [one_smul] at floor
  have low := mul_le_mul_of_nonneg_left (floor.trans (opNorm_le_frobeniusNorm _))
    (by positivity : 0 ≤ (2:ℝ)^m)
  have high := (frobeniusNorm_le_opNorm_mul_sqrt_card (M w-1)).trans
    (mul_le_mul_of_nonneg_right (deviation_op
      (a.model.unitary _ (a.domain (V.mono (a.start m) (sub hw))))) (sqrt_nonneg _))
  linarith only [low,le,high,a.length]

theorem movement : Movement S M := by
  let : Nonempty I := a.model.dimension
  constructor
  · by_contra! miss
    by_cases ne : ∃ w ∈ S, w ≠ 1
    · obtain ⟨w,hw,nw⟩ := ne
      exact a.no_failure sub diff hw nw (Or.inl miss)
    push Not at ne
    rw [minCoeff_empty ne] at miss
    norm_num [gapMargin] at miss
  · intro x hx nx
    exact le_of_not_gt fun small => a.no_failure sub diff hx nx (Or.inr small)

end Iteration
end BabaiDiameter.Motion
