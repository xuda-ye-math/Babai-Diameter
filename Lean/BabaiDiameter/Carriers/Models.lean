import BabaiDiameter.Carriers.Projective
import CFSG.Adapters.LinearCatalogStated
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeCCarrier
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier

/-! Realizing every classical carrier from the classification input as a projective matrix group. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti CFSG.Open
open CFSG.QuasithinUnique.SQTK CFSG.RankThree.PartTwo.Census

def tag (f : ClassicalFamily) (r : ℕ) (q : PrimePower) : StatedLieTag :=
  match f with
  | .linear => .PSL
  | .unitary => .PSU
  | .symplectic => .PSp
  | .oddOrthogonal => if r = 2 ∨ q.p = 2 then .PSp else .POmegaOdd
  | .evenPlus => .POmegaPlus
  | .evenMinus => .POmegaMinus

def parameter (f : ClassicalFamily) (r : ℕ) : ℕ :=
  match f with
  | .linear | .unitary => r+1
  | _ => r

theorem models (f : ClassicalFamily) (r : ℕ) (q : PrimePower)
    (v : (f.index r q).Valid) :
    StatedClassicalModel (ValidLieTypeIndex.Group ⟨_,v⟩)
      (tag f r q) (parameter f r) q.p q.exponent := by
  cases f with
  | linear => exact StatedAPI.statedClassicalModel_of_mulEquiv_typeA v (MulEquiv.refl _)
  | unitary => exact statedClassicalModel_twistedA r q v (MulEquiv.refl _)
  | symplectic => exact statedClassicalModel_typeC r q v (MulEquiv.refl _)
  | evenPlus => exact statedClassicalModel_typeD r q v (MulEquiv.refl _)
  | evenMinus => exact statedClassicalModel_typeTwistedD r q v (MulEquiv.refl _)
  | oddOrthogonal =>
    have low : 2 ≤ r := v.1.1
    rcases low.eq_or_lt with eq | high
    · subst r
      simp only [tag, true_or, ite_true, parameter]
      exact statedClassicalModel_typeB2 q v (MulEquiv.refl _)
    by_cases even : q.p = 2
    · rw [tag,ite_eq_left (Or.inr even)]
      exact statedClassicalModel_typeB_even r q v even high (MulEquiv.refl _)
    · rw [tag,ite_eq_right (not_or.mpr ⟨high.ne',even⟩)]
      exact statedClassicalModel_typeB_odd r q v even high (MulEquiv.refl _)

end BabaiDiameter.Carriers
