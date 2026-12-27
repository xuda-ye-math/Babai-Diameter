import BabaiDiameter.Passes.Uniform
import BabaiDiameter.InnerKernel.Remainder

/-! A common budget for the soluble and small kernel alternatives. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

open InnerKernel

noncomputable def bill (X r : ℝ) := Length.stretch X * (r+6*X) + 6*X*r

theorem bill_ge (big : 1 ≤ X) (large : 1 ≤ R) : 6*X ≤ bill X R := by
  unfold bill Length.stretch
  have t : 0 ≤ X^(10^7)*(R+6*X) := by positivity
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ 6*X) large).trans
    (le_add_of_nonneg_left t)

theorem finish [Finite G] [Finite H] (big : 1 ≤ X) (hi : 2 ≤ log X)
    (large : 1 ≤ R) (g : Generating V S s X) (p : ⁅P,P⁆ = P) {f : G →* H}
    (l : P ≤ f.ker) (sz : log (Nat.card H) ≤ X) {D : Subgroup H}
    (small : Group.IsSolvable D ∨ (Nat.card D:ℝ) ≤ 2*X)
    (h : Hold V (R*s) P (D.comap f)) : Hold V (bill X R*s) P f.ker := by
  have sn := g.pos
  have en : 0 ≤ Length.stretch X := by unfold Length.stretch; positivity
  unfold bill
  rw [add_mul]
  rcases small with a|b
  · apply (soluble g sz big hi p h (by positivity)).mono
    rw [mul_assoc (Length.stretch X) _ s,add_mul R]
    exact le_add_of_nonneg_right (by positivity)
  · apply (InnerKernel.small g l h (by positivity) b).mono
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact le_of_eq (by ring)

end BabaiDiameter.Passes
