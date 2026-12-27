import BabaiDiameter.Carriers.Points

/-! Direct use of the minuscule, doubled minuscule and triality carriers. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

variable {q : PrimePower}

theorem e6 (hv : (LieTypeIndex.E6 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (E6Minuscule.points i.Closure) i.steinberg (by decide) (by decide)

theorem e7 (hv : (LieTypeIndex.E7 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (E7Minuscule.points i.Closure) i.steinberg (by decide) (by decide)

theorem twistedE6 (hv : (LieTypeIndex.twistedE6 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (E6DoubledMinuscule.points i.Closure) i.steinberg (by decide) (by decide)

theorem triality (hv : (LieTypeIndex.trialityD4 q).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (D4Tripled.points i.Closure) i.steinberg (by decide) (by decide)

end BabaiDiameter.Carriers
