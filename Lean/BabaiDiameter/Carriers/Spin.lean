import BabaiDiameter.Carriers.Points

/-! The spin carriers supply covers in dimensions up to the matrix test threshold. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

variable {q : PrimePower}

theorem odd (hv : (LieTypeIndex.B n q).Valid) (h : 2^n ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  have a : 2 ≤ n := hv.1.1
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  apply points (TypeBSpinCarrier.points (n-1) i.Closure) i.steinberg
  · exact Fintype.card_pos
  · rwa [TypeBSpinCarrier.dimension,Fintype.card_finset,Fintype.card_fin,
      Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem plus (hv : (LieTypeIndex.D n q).Valid) (h : 2^n ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  apply points (TypeDSpinCarrier.points n hv.1 i.Closure) i.steinberg
  · exact Fintype.card_pos
  · rwa [TypeDSpinCarrier.dimension,Fintype.card_finset,Fintype.card_fin]

theorem minus (hv : (LieTypeIndex.twistedD n q).Valid) (h : 2^n ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  apply points (TypeDSpinCarrier.points n hv.1 i.Closure) i.steinberg
  · exact Fintype.card_pos
  · rwa [TypeDSpinCarrier.dimension,Fintype.card_finset,Fintype.card_fin]

end BabaiDiameter.Carriers
