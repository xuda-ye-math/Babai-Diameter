import BabaiDiameter.Averaging.Square

/-! Operator inequalities for finite mixtures of squared averages. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Matrix HS
variable {G I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {ρ : Law (Law G)} {μ : Law G} {M : G → Matrix I I ℂ}

theorem average_le (unit : ∀ y ∈ μ.support, M y ∈ unitaryGroup I ℂ)
    (A : Matrix I J ℂ) : (avg μ M * A).frobeniusNorm ≤ A.frobeniusNorm := by
  rw [avg_mul]
  exact (avg_norm _ _).trans (μ.ex_le_const_support (fun y hy => (isometry (unit y hy) _).le))

end BabaiDiameter.Averaging
