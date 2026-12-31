import BabaiDiameter.Uniform.Sporadic
import BabaiDiameter.Uniform.Alternating
import BabaiDiameter.Models.Matrix

/-! The two remaining uniform estimates only need Lie-type carriers. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open TauCeti
universe u

def Lie (C : ℝ) (b : ℕ) : Prop :=
  ∀ i : ValidLieTypeIndex, ∀ [Fintype i.Group] [IsSimpleGroup i.Group],
    ¬ IsMulCommutative i.Group → Bounds i.Group C b

end BabaiDiameter.Uniform
