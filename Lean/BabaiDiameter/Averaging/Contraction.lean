import BabaiDiameter.Averaging.Square

/-! Operator inequalities for finite mixtures of squared averages. -/
set_option autoImplicit false
namespace BabaiDiameter.Averaging
open Matrix HS
variable {G I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {ρ : Law (Law G)} {μ : Law G} {M : G → Matrix I I ℂ}

def Valid (ρ : Law (Law G)) (M : G → Matrix I I ℂ) :=
  ∀ μ ∈ ρ.support, ∀ y ∈ μ.support, M y ∈ unitaryGroup I ℂ

theorem average_le (unit : ∀ y ∈ μ.support, M y ∈ unitaryGroup I ℂ)
    (A : Matrix I J ℂ) : (avg μ M * A).frobeniusNorm ≤ A.frobeniusNorm := by
  rw [avg_mul]
  exact (avg_norm _ _).trans (μ.ex_le_const_support (fun y hy => (isometry (unit y hy) _).le))

theorem adjoint_le (unit : ∀ y ∈ μ.support, M y ∈ unitaryGroup I ℂ)
    (A : Matrix I J ℂ) : ((avg μ M)ᴴ * A).frobeniusNorm ≤ A.frobeniusNorm := by
  rw [avg_adj]
  apply average_le
  intro y hy
  exact ⟨by rw [show star (M y)ᴴ = M y from conjTranspose_conjTranspose _]
            exact (unit y hy).2,
    by rw [show star (M y)ᴴ = M y from conjTranspose_conjTranspose _]
       exact (unit y hy).1⟩

namespace Valid
variable (h : Valid ρ M) (A : Matrix I J ℂ)
include h

theorem square_le :
    (op ρ M * A).frobeniusNorm^2 ≤ dot A (op ρ M*A) := by
  rw [value,op,avg_mul]
  apply (avg_sq _ _).trans
  refine ρ.ex_mono_support fun μ hμ => ?_
  rw [square,Matrix.mul_assoc]
  exact pow_le_pow_left₀ (frobeniusNorm_nonneg _) (adjoint_le (h μ hμ) _) _

theorem norm_le : (op ρ M * A).frobeniusNorm ≤ A.frobeniusNorm := by
  apply (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  apply (h.square_le A).trans
  rw [value]
  exact ρ.ex_le_const_support fun μ hμ =>
    pow_le_pow_left₀ (frobeniusNorm_nonneg _) (average_le (h μ hμ) _) _

theorem split_le :
    (op ρ M*A).frobeniusNorm^2 + (A-op ρ M*A).frobeniusNorm^2 ≤ A.frobeniusNorm^2 := by
  rw [HS.sub_sq]
  linarith only [h.square_le A]

end Valid
end BabaiDiameter.Averaging
