import BabaiDiameter.Models.Bounds
import BabaiDiameter.Models.Families

/-! Matrix covers for all nonabelian simple Lie-type candidates. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open TauCeti Assembly
universe u

theorem all (i : ValidLieTypeIndex) [Fintype i.Group] [IsSimpleGroup i.Group]
    (na : ¬ IsMulCommutative i.Group) : Covered i.Group := by
  by_cases lo : LowDegree.Bounded i.Group
  · exact Or.inr lo
  obtain ⟨t,n,p,f,cl,hi,h⟩ := exists_model i lo
  exact branch na cl hi h (size cl h)

end BabaiDiameter.Models
