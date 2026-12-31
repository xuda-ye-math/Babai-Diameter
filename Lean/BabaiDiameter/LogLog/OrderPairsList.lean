import BabaiDiameter.LogLog.ScreenRetained

/-! Group elements read off from the even and odd powers of a cycle. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

def Listed (t : ℕ) (x h z : G) : Prop :=
  (∃ i : ℕ, 0 < i ∧ i < t ∧ (z = x^i ∨ z = h*x^i*h⁻¹)) ∨
    ∃ i : ℕ, i < t ∧ (z = h*x^i ∨ z = x^(i+1)*h⁻¹)

end BabaiDiameter.LogLog.Orders
