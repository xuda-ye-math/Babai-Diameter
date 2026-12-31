import BabaiDiameter.Energy.Bounds

/-! All single and paired energies are confined to one positive interval. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X R b c t : ℝ} {A S : Finset G} {v : G → ℝ}

noncomputable def logRange (k X : ℝ) := 10^42 * (k * log X) * log X

end BabaiDiameter
