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

namespace CutData
variable [DecidableEq G] [IsSimpleGroup G] {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

omit [IsSimpleGroup G] in
include s in
theorem conjugated_commutator (g : G) :
    g*h.witness (i+1)*g⁻¹ = ⁅input h i g,input h i (g*h.conjugator i)⁆ := by
  rw [(h.recurrence s.depth).2]
  exact (map_commutatorElement (MulAut.conj g) _ _).trans (by
    simp [input,MulAut.conj_apply,_root_.mul_assoc])

noncomputable def cost (h : FailedWindow k X S v R A r) (s : h.Selected i j m) (g : G) :=
  displacement s.vector (input h i g)^2 + displacement s.vector (input h i (g*h.conjugator i))^2

theorem good_energy {g : G} (good : ¬ c.bad g) :
    let y := g*h.witness (i+1)*g⁻¹
    (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤
      50 * minorWeight k X ^ 2 * cost h s g := by
  have p := not_or.mp good
  have a := le_of_not_gt p.1
  have b := le_of_not_gt p.2
  dsimp only
  rw [conjugated_commutator (s:=s),commutatorElement_inv]
  unfold cost projected
  linarith only [projected_square s.vector c.projection a b,
    projected_square s.vector c.projection b a]

theorem exceptional_energy (g : G) :
    let y := g*h.witness (i+1)*g⁻¹
    (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤
      quadratic v (h.witness (i+1)) s.center g := by
  let y := g*h.witness (i+1)*g⁻¹
  have le := projected_le c.projection s.vector y⁻¹
  rw [displacement_inv] at le
  change (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤ displacement s.vector y^2
  linarith only [projected_le c.projection s.vector y,le]

end CutData
end BabaiDiameter
