import BabaiDiameter.Compare.Score
import BabaiDiameter.Averaging.Contraction

/-! One observation and the ideal estimate obtained by undoing its two multipliers. -/
set_option autoImplicit false
namespace BabaiDiameter.Compare
open Matrix HS Averaging Testing
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {μ : Law G} {k : G}

noncomputable def part (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k : G) :=
  avg μ M * (M k*γ)

noncomputable def readout (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k z : G) :=
  (M z)ᴴ * part M γ μ k

noncomputable def back (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k y : G) :=
  (M k)ᴴ * readout M γ μ k y

noncomputable def effect (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (k : G) (P : Matrix I I ℂ) :=
  (M k)ᴴ * (P * (M k*γ))

omit [Group G] [DecidableEq I] [Fintype J] in
theorem back_avg : avg μ (back M γ μ k) = effect M γ k (square M μ) := by
  rw [effect,square,Matrix.mul_assoc,avg_adj,avg_mul,mul_avg]
  rfl

omit [Group G] [DecidableEq I] in
theorem effect_dot (P : Matrix I I ℂ) :
    dot γ (effect M γ k P) = dot (M k*γ) (P*(M k*γ)) := (dot_adj _ _ _).symm

theorem adj_norm {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ) (A : Matrix I J ℂ) :
    (Uᴴ*A).frobeniusNorm = A.frobeniusNorm :=
  frobeniusNorm_isometry_mul (V := Uᴴ) (by rw [conjTranspose_conjTranspose]; exact h.2) _

omit [Fintype J] in
theorem undo {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ) (A : Matrix I J ℂ) :
    U*(Uᴴ*A) = A := by rw [← Matrix.mul_assoc,show U*Uᴴ = 1 from h.2,Matrix.one_mul]

end BabaiDiameter.Compare
