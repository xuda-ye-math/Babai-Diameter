import BabaiDiameter.Columns.TargetSize
import BabaiDiameter.Sections.Permutation

/-! Every simple quotient of a subgroup of the column action has small degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

theorem small_degree [Finite H] [IsSimpleGroup H] [Fintype J]
    (h : Setting V s Y D M e π χ) (w : Window V s Y D T)
    {A : Subgroup (Target χ T)} (q : A →* H) (onto : Function.Surjective q) :
    Sections.Degree H (2*Fintype.card I^2) := by
  have f : ∀ j, Finite (colGroup χ j T) := h.finite w
  have p : Finite (Target χ T) := h.finite_target w
  let B := Σ j, colGroup χ j T
  let : MulAction A B := {
    smul := fun a b => ⟨b.1,a.val b.1 b.2⟩
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have : FaithfulSMul A B := by
    constructor
    intro a b eq
    apply Subtype.ext
    funext j
    apply MulEquiv.ext
    intro x
    have t : (⟨j,a.val j x⟩ : B) = ⟨j,b.val j x⟩ := eq ⟨j,x⟩
    exact eq_of_heq (Sigma.mk.inj t).2
  exact (Sections.of_permutation B q onto).mono (h.degree w)

end BabaiDiameter.Columns
