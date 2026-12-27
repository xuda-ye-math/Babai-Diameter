import BabaiDiameter.Exceptional.Branches
import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Catalog

/-! The fixed-field model of the large Ree family. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti CFSG.Blueprint CFSG.TauCetiBridge.ReeF4

theorem large_model (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    ReeTitsModel (ValidLieTypeIndex.Group ⟨_,hv⟩) .twistedF4 2 (2*m+1) := by
  have hfin : ∀ d : ReeF4LieIndex, Finite d.1.fixedField := fun _ => inferInstance
  have hchar : ∀ d : ReeF4LieIndex, CharP d.1.fixedField 2 := fun _ => inferInstance
  have := hfin (ReeF4LieIndex.of m hv)
  have := hchar (ReeF4LieIndex.of m hv)
  have hm : 1 ≤ m := hv.1
  have hhalf : (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent = m :=
    SuzukiReeIndex.halfExponent_reeF4 m hv
  obtain ⟨e⟩ := nonempty_candidate_equiv_reeF4 (ReeF4LieIndex.of m hv)
  rw [hhalf] at e
  have hK := card_fixedField_reeF4 (ReeF4LieIndex.of m hv)
  rw [hhalf] at hK
  refine ⟨⟨Nat.prime_two,by omega,rfl,rfl,⟨m,rfl⟩,by omega⟩,m,rfl,?_⟩
  exact ⟨(ReeF4LieIndex.of m hv).1.fixedField,inferInstance,inferInstance,hK,
    ⟨e.trans (nativeModelEquiv m).symm⟩⟩

end BabaiDiameter.Exceptional
