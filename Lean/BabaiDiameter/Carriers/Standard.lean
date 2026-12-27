import BabaiDiameter.Carriers.Points

/-! Linear, unitary and symplectic families in the range of the matrix test. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

variable {q : PrimePower}

theorem linear (hv : (LieTypeIndex.A n q).Valid) (h : n+1 ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (SlStd.points n i.Closure) i.steinberg (Nat.succ_pos n) h

theorem unitary (hv : (LieTypeIndex.twistedA n q).Valid) (h : n+1 ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (SlStd.points n i.Closure) i.steinberg (Nat.succ_pos n) h

theorem symplectic (hv : (LieTypeIndex.C n q).Valid) (h : 2*n ≤ limit) :
    Bounded (ValidLieTypeIndex.Group ⟨_,hv⟩) := by
  have a : 3 ≤ n := hv.1.1
  let i : ValidLieTypeIndex := ⟨_,hv⟩
  exact points (SpStd.points (n-1) i.Closure) i.steinberg (by omega) (by omega)

end BabaiDiameter.Carriers
