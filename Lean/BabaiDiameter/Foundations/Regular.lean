import BabaiDiameter.Reduction.Window
import Shared.Algebra.Representations.Basic

/-! Centering and complexification of counting-measure displacement.
The short conjugator estimate holds on the entire regular module, since a
constant shift has no displacement and the imaginary part cannot reduce it. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G]

noncomputable def complexVector (v : G → ℝ) : G → ℂ := fun x => v x

omit [Group G] in
theorem complexVector_norm (v : G → ℝ) : l2Norm (complexVector v) = l2Norm v :=
  l2Norm_ofReal (𝕜 := ℂ) v

end BabaiDiameter
