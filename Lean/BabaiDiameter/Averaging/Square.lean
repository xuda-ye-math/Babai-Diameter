import BabaiDiameter.Floor.Dominate
import BabaiDiameter.Energy.Minimax
import BabaiDiameter.Cover.Draws
import BabaiDiameter.Floor.Numbers

/-! The averaged positive contraction and its law of differences. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Matrix HS Conjugacy Moments
variable {G I J : Type*} [Fintype I] [Fintype J]
  (ρ : Law (Law G)) (M : G → Matrix I I ℂ) (A B : Matrix I J ℂ)

noncomputable def square (M : G → Matrix I I ℂ) (μ : Law G) :=
  (avg μ M)ᴴ * avg μ M

end BabaiDiameter.Averaging
