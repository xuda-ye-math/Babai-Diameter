import BabaiDiameter.Commuting.Small
import BabaiDiameter.Tensor.Cardinality

/-! Weighted Gram matrices factor through one coordinate per diagonal entry. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

variable {w : J → I → ℂ}
def gram (ρ : Matrix I I ℂ) (w : J → I → ℂ) : Matrix J J ℂ :=
  of fun x y => (ρ*((diagonal (w x))ᴴ*diagonal (w y))).trace

theorem hermitian (h : ρ ∈ states I) (w : J → I → ℂ) : (gram ρ w).IsHermitian := by
  ext x y
  rw [gram,conjTranspose_apply,of_apply,of_apply,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,h.1.isHermitian.eq,trace_mul_comm]

theorem diag (h : ρ ∈ states I) (p : ∀ x i, ‖w x i‖ = 1) (x : J) : gram ρ w x x = 1 := by
  have e : (diagonal (w x))ᴴ*diagonal (w x) = 1 := (diag_unit.mpr (p x)).1
  rw [gram,of_apply,e,Matrix.mul_one,h.2]

theorem factor (ρ : Matrix I I ℂ) (w : J → I → ℂ) (x y : J) :
    gram ρ w x y = ∑ i, (ρ i i * star (w x i)) * w y i := by
  rw [gram,of_apply,diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,mul_diagonal,mul_assoc]
  rfl

end BabaiDiameter.Commuting
