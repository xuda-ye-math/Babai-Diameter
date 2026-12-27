import BabaiDiameter.Passes.Maximal

/-! A single induction step for bounded permutation degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

open InnerKernel
variable {U : ℝ}

noncomputable def step (X Z R : ℝ) :=
  (2*X)^14 * (6*X*bill X (fee X R Z Z))

theorem step_ge (big : 1 ≤ X) (e : 6*X ≤ R) (l : 6*X ≤ Z) :
    6*X ≤ step X Z R := by
  have f := fee_ge big (by linarith : 1 ≤ Z) e l
  have b := bill_ge big (by linarith : 1 ≤ fee X R Z Z)
  have k : 1 ≤ bill X (fee X R Z Z) := by linarith
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ 6*X) k).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))

theorem advance (big : 1 ≤ X) (hi : 2 ≤ log X) (e : 6*X ≤ R)
    (lo : 1 ≤ U) (u : U ≤ 2*X) (y : Y ≤ 2*X) (sm : 20*log U^2 ≤ Y)
    (ests : Estimates.{u} X Z) (prev : OnSubgroups.{u} X Y R) :
    OnSubgroups.{u} X U (step X Z R) := by
  have f := fee_ge big (by linarith only [big,ests.large] : 1 ≤ Z) e ests.large
  have b := bill_ge big (by linarith : 1 ≤ fee X R Z Z)
  have k : 1 ≤ bill X (fee X R Z Z) := by linarith
  have z : OnSubgroups.{u} X U (U^14*(6*X*bill X (fee X R Z Z))) := transitive big k (maximal big hi e u y sm ests prev)
  intro G _ _ V S s P A _ g p l d
  exact (z g p l d).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ U) u _) (by positivity))
    g.pos)

end BabaiDiameter.Passes
