import BabaiDiameter.Models.Bounds
import BabaiDiameter.Models.Families
import BabaiDiameter.Assembly.Matrix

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

theorem covers : MatrixCovers :=
  ⟨0,fun i _ _ na _ _ => all i na⟩

theorem of_estimates {C : ℝ} {b : ℕ} (cfsg : ClassificationStatement.{0})
    (degree : Expenses.DegreeBound.{0} C) (cc : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) : QuasipolynomialDiameter.{u} :=
  of_covers cfsg covers degree cc outer

end BabaiDiameter.Models
