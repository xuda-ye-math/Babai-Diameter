import BabaiDiameter.LogLog.SlenderGramFunctionals

/-! Project only the columns and control each matrix coefficient. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

theorem compress {Y : Type} [Fintype Y] (hp : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ)
    (u : Y → I → ℂ) (unit : ∀ y i, ‖u y i‖ = 1) :
    ∃ D : Matrix Y Y ℂ, (D.rank:ℝ) ≤ 2*P.rank ∧ ∀ y z,
      ‖trace (ρ*((diagonal (u y))ᴴ*diagonal (u z))) - D y z‖ ≤
        √ρ.opNorm * (2*(diagonal (u z)*P-P*diagonal (u z)).frobeniusNorm) := by
  obtain ⟨E,r,b⟩ := low_space hp
  let A : Matrix Y I ℂ := Matrix.of fun y => probe P ρ (u y)
  let B : Matrix I Y ℂ := Matrix.of fun i z => phase P (u z) i
  refine ⟨A*(E*B),?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr <| (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)) r
  intro y z
  rw [←evaluate hp st supp]
  change ‖probe P ρ (u y) ⬝ᵥ phase P (u z) -
    probe P ρ (u y) ⬝ᵥ (E *ᵥ phase P (u z))‖ ≤ _
  rw [←dotProduct_sub]
  exact (norm_dotProduct_le _ _).trans (mul_le_mul (probe_cost hp st supp _ (unit y)) (b _)
    (l2Norm_nonneg _) (sqrt_nonneg _))

end Slender

end BabaiDiameter.LogLog.Packing
