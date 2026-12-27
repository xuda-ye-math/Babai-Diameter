import BabaiDiameter.Carriers.Points

/-! The four half-Frobenius families have bounded matrix covers over their defining closures. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

variable {m : ℕ}

theorem suzuki (hv : (LieTypeIndex.suzuki m).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (SpStd.points 1 i.Closure) i.steinberg
    (by decide) (by decide)

theorem reeG2 (hv : (LieTypeIndex.reeG2 m).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (K:=i.Closure) (n:=7) _ i.steinberg
    (by decide) (by decide)

theorem reeF4 (hv : (LieTypeIndex.reeF4 m).Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (K:=i.Closure) (n:=26) _ i.steinberg
    (by decide) (by decide)

theorem tits (hv : LieTypeIndex.tits.Valid) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (K:=i.Closure) (n:=26) _ i.steinberg
    (by decide) (by decide)

end BabaiDiameter.Carriers
