import BabaiDiameter.Escape.Conjugation

/-! Faithfulness on the central quotient and a quadratic dimension bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Matrix Module
variable {H K I : Type*} [Group H] [Field K] [Fintype I] [DecidableEq I]
  (ρ : H →* Matrix I I K)

theorem center_le : Subgroup.center H ≤ (conjugator ρ).ker := by
  intro x hx
  refine (central ρ x).mpr fun y => ?_
  rw [← Subgroup.mem_center_iff.mp hx y,mul_inv_cancel_right]

noncomputable def quotientAction :
    H ⧸ Subgroup.center H →* Module.End K (space ρ) :=
  QuotientGroup.lift _ _ (center_le ρ)

theorem quotient_faithful (inj : Function.Injective ρ) :
    Function.Injective (quotientAction ρ) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro q
  induction q using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    have he := (central ρ x).mp hx
    apply Subgroup.mem_bot.mpr
    apply (MonoidHom.mem_ker (f:=QuotientGroup.mk' (Subgroup.center H)) (x:=x)).mp
    rw [QuotientGroup.ker_mk']
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    have eq := inj (he y)
    exact (mul_inv_eq_iff_eq_mul.mp eq).symm

theorem dim_bound : finrank K (space ρ) ≤ Fintype.card I ^ 2 := by
  apply (space ρ).finrank_le.trans
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,sq]

noncomputable def linearQuotient :
    H ⧸ Subgroup.center H →* Matrix (Fin (finrank K (space ρ))) (Fin (finrank K (space ρ))) K :=
  (LinearMap.toMatrixAlgEquiv (finBasis K (space ρ))).toMonoidHom.comp (quotientAction ρ)

theorem linear_faithful (inj : Function.Injective ρ) :
    Function.Injective (linearQuotient ρ) :=
  (LinearMap.toMatrixAlgEquiv (finBasis K (space ρ))).injective.comp (quotient_faithful ρ inj)

theorem positive_dim [Nonempty I] : 0 < finrank K (space ρ) := by
  have mem : (1:Matrix I I K) ∈ space ρ := Submodule.subset_span ⟨1,map_one ρ⟩
  have nz : (⟨1,mem⟩ : space ρ) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  let : Nontrivial (space ρ) := ⟨_,_,nz⟩
  exact Module.finrank_pos

end BabaiDiameter.Escape
