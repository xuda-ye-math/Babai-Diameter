import BabaiDiameter.LogLog.QuantumPlateau
import BabaiDiameter.LogLog.OrderPairs

/-! Common projection and state for order tests on a ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

def Available {G : Type} [Group G] (V : BallSystem G) (K F : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (U : G →* Matrix I I ℂ) (ρ P : Matrix I I ℂ),
    (∀ x, U x ∈ unitaryGroup I ℂ) ∧ Quantum.State ρ ∧ IsStarProjection P ∧
    1 ≤ P.rank ∧ 10^8*(P.rank:ℝ)*Real.log (2*K) ≤ F ∧ P ≤ (K^3*(P.rank:ℝ)) • ρ ∧
    (∀ z ∈ V.sets (K^2), (P*U z-U z*P).frobeniusNorm ≤ Real.sqrt (P.rank:ℝ)/K^20) ∧
    (∀ z ∈ V.sets (K^2), z ≠ 1 → ‖trace (ρ*U z)‖ ≤ 1/K^40)

end BabaiDiameter.LogLog.Orders
