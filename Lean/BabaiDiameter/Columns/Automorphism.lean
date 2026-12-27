import BabaiDiameter.Columns.Transform

/-! Invertible column actions with exact multiplication on the test domain. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

abbrev Target (χ : J → G → ℂˣ) (T : Set G) := ∀ j, MulAut (colGroup χ j T)

namespace Common
variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
include h w

theorem inverse (j : J) (p : Fixed V s Y π 50 x) (q : Fixed V s Y π 50 y) (t : x*y=1)
    (v : colGroup χ j T) : w.transform h j p (w.transform h j q v) = v := by
  have r : Fixed V s Y π 50 (x*y) := t.symm ▸ fixed_one h.toSystem.toAction 50
  have u : w.transform h j r = MonoidHom.id _ := by
    generalize t' : x*y = z at r ⊢
    rw [t] at t'
    subst z
    exact w.transform_id h j _
  rw [w.transform_mul h j p q r] at u
  exact DFunLike.congr_fun u v

theorem bijective (j : J) (p : Fixed V s Y π 50 x) :
    Function.Bijective (w.transform h j p) := by
  have q := p.inv h.toSystem.toAction (by decide)
  exact Function.bijective_iff_has_inverse.mpr ⟨w.transform h j q,
    w.inverse h j q p (inv_mul_cancel _),w.inverse h j p q (mul_inv_cancel _)⟩

open scoped Classical
noncomputable def action (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
    (x : G) : Target χ T :=
  fun j => if p : Fixed V s Y π 50 x then
    MulEquiv.ofBijective (w.transform h j p) (w.bijective h j p) else 1

theorem action_eq (p : Fixed V s Y π 50 x) (j : J) (v : colGroup χ j T) :
    w.action h x j v = w.transform h j p v := by
  rw [action,dite_eq_left p,MulEquiv.ofBijective_apply]

theorem act (p : Fixed V s Y π 50 y) {v : colGroup χ j T}
    (a : x ∈ R) (eq : v.val = column χ j T x) :
    (w.action h y j v).val = column χ j T (y*x*y⁻¹) := by
  rw [w.action_eq h p,w.apply_transform h p a eq]

theorem identity : w.action h 1 = 1 := by
  funext j
  apply MulEquiv.ext
  intro v
  rw [w.action_eq h (fixed_one h.toSystem.toAction _),w.transform_id]
  rfl

theorem multiply (p : Fixed V s Y π 50 x) (q : Fixed V s Y π 50 y)
    (r : Fixed V s Y π 50 (x*y)) : w.action h (x*y) = w.action h x * w.action h y := by
  funext j
  apply MulEquiv.ext
  intro v
  change _ = w.action h x j (w.action h y j v)
  rw [w.action_eq h p,w.action_eq h q,w.action_eq h r,w.transform_mul h j p q r]
  rfl

end Common

end BabaiDiameter.Columns
