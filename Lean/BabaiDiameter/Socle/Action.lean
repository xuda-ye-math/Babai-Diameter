import BabaiDiameter.Socle.Centralizer
import BabaiDiameter.FactorAction.Inner

/-! Transporting the conjugation action to an explicit product of groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

open FactorAction
variable [A.Normal]

def action (e : H ≃* A) : G →* MulAut H :=
  (MulAut.congr e.symm).toMonoidHom.comp MulAut.conjNormal

theorem action_eq (e : H ≃* A) (x : G) (y : H) :
    (e (action e x y)).val = x*(e y).val*x⁻¹ := by
  change (e (e.symm (MulAut.conjNormal x (e y)))).val = _
  rw [MulEquiv.apply_symm_apply,MulAut.conjNormal_apply]

theorem contains (e : H ≃* A) : inn H ≤ (action e).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨(e x).val,MulEquiv.ext ?_⟩
  intro y
  apply e.injective
  apply Subtype.ext
  rw [action_eq,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rfl

theorem ker_action (e : H ≃* A) : (action e).ker = centralizer (A : Set G) :=
  (MonoidHom.ker_comp_of_injective _ (MulAut.congr e.symm).toMonoidHom
    (MulAut.congr e.symm).injective).trans ker_conj

omit [A.Normal] in
theorem factor {L : Type*} [Group L] (p : L →* G) (h : Function.Surjective p)
    (q : G →* MulAut H) (u : inn H ≤ q.range) : inn H ≤ (q.comp p).range := by
  rw [MonoidHom.range_comp,p.range_eq_top_of_surjective h,Subgroup.map_top]
  exact u

omit [A.Normal] in
theorem faithful [Finite G] (r : Reduced G) (e : H ≃* soc G) :
    Function.Injective (action e) := (action e).ker_eq_bot_iff.mp
  ((ker_action _).trans r.centralizer_eq)

end BabaiDiameter.Socle
