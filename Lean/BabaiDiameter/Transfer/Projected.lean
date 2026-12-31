import BabaiDiameter.Transfer.Commutator
import BabaiDiameter.Transfer.Bad

/-! Projection of a second moment, including the good and exceptional
parts of a principal step. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped commutatorElement
variable {G : Type*} [Group G] [Fintype G]
  {P : Matrix G G ℂ}

noncomputable def projected (P : Matrix G G ℂ) (v : G → ℝ) (g : G) :=
  l2Norm (P *ᵥ jump v g)^2

omit [Group G] in
theorem outer_projection (p : IsStarProjection P) (w : G → ℂ) :
    hs P (outer w) = l2Norm (P *ᵥ w)^2 := by
  have eq : star (P *ᵥ w) ⬝ᵥ P *ᵥ w = star w ⬝ᵥ P *ᵥ w := by
    rw [star_mulVec,p.conjTranspose_eq,← dotProduct_mulVec,mulVec_mulVec,p.mul_self]
  rw [hs,p.conjTranspose_eq,outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
    ← eq,star_dotProduct_self_eq_l2Norm_sq]
  rfl

theorem projected_trace (p : IsStarProjection P) (μ : Law G) (v : G → ℝ) :
    hs (jumpMoment μ v) P = μ.ex (projected P v) := by
  rw [jumpMoment,moment,hs_matMean]
  exact μ.ex_congr fun g => (hs_comm _ _).trans (outer_projection p _)

theorem projected_le (p : IsStarProjection P) (v : G → ℝ) (g : G) :
    projected P v g ≤ displacement v g^2 := by
  rw [projected,← jump_norm v g]
  exact pow_le_pow_left₀ (l2Norm_nonneg _)
    ((opNorm_le_one_iff.mp p.opNorm_le_one) _) 2

end BabaiDiameter
