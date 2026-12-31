import BabaiDiameter.TestingRows.Pool

/-! Record the columns of one row simultaneously across all blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases
variable {J G : Type*} [Group G]

def profile (χ : J → G → ℂˣ) (T : Set G) (x : G) := fun j => column χ j T x

end BabaiDiameter.TestingRows
