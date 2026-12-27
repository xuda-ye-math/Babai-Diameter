import BabaiDiameter.Eigen.Small
import BabaiDiameter.Layers.Maximum

/-! The scalar case for a self-centralizing normal subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Subgroup Length
variable [Finite G] [Group.IsSolvable G] [FiniteDimensional K V] [Nontrivial V]
  {x : ℝ} {ρ : G →* (V ≃ₗ[K] V)}

theorem scalar_case (p : Prior x) (fit : (finrank K V:ℝ) ≤ 1+2*x)
    (inj : Function.Injective ρ) {D : Subgroup G} [D.Normal]
    (two : Layers.Two D) (cover : centralizer (D : Set G) ≤ D)
    (sc : ∀ z ∈ centralizer (D : Set G), Scalar ρ z) :
    Subgroup.derivedSeries G (Length.allowance (finrank K V) + 1) = ⊥ := by
  let Z := centralizer (D : Set G)
  have z : Z ≤ center G := fun g hg =>
    mem_center_iff.mpr (fun _ => scalar_commute _ inj (sc g hg))
  let f := QuotientGroup.mk' Z
  let A := D.map f
  have bound : Nat.card A ≤ (finrank K V)^2 := size inj two sc
  by_cases big : 2 ≤ finrank K V
  · have : A.Normal := Normal.map ‹D.Normal› f (QuotientGroup.mk'_surjective _)
    exact automorphism_case p big fit bound ((MulAut.conjNormal (H:=A)).comp f)
      (action_kernel cover z)
  · have small : (finrank K V)^2 ≤ 1 :=
      (Nat.pow_le_pow_left (by omega : finrank K V ≤ 1) 2).trans (by norm_num)
    have k : Nat.card A = 1 := le_antisymm (bound.trans small) Nat.card_pos
    exact later (trivial_case (D:=D) le_rfl z k) (by omega)

end BabaiDiameter.Eigen
