import BabaiDiameter.Columns.Read

/-! The column transformation maps the smaller column group into itself. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}

namespace Common
variable (w : Common V s Y D χ T R)

theorem member (w : Common V s Y D χ T R) (j : J) (a : x ∈ R) :
    column χ j T x ∈ colGroup χ j T := by
  let u := generator χ j (⟨x,a⟩ : R)
  have eq : ((w.bridge j).choose u).val = column χ j T x := (w.bridge j).choose_spec u
  rw [← eq]
  exact Subtype.property _

variable [DecidableEq J] (h : Setting V s Y D M e π χ)
include h w

theorem preserves (j : J) (p : Fixed V s Y π 50 y)
    (v : colGroup χ j T) : w.raw j p v ∈ colGroup χ j T := by
  apply closed _ _ _ v
  intro a
  rw [w.formula h p (w.inc a.2) rfl]
  exact w.member _ (w.next _ p.1 _ a.2)

noncomputable def transform (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
    (j : J) (p : Fixed V s Y π 50 y) : colGroup χ j T →* colGroup χ j T :=
  (w.raw j p).codRestrict _ (w.preserves h j p)

theorem apply_transform (p : Fixed V s Y π 50 y) {v : colGroup χ j T}
    (a : x ∈ R) (eq : v.val = column χ j T x) :
    (w.transform h j p v).val = column χ j T (y*x*y⁻¹) :=
  w.formula h p a eq

theorem transform_id (j : J) (p : Fixed V s Y π 50 1) :
    w.transform h j p = MonoidHom.id _ := by
  apply Columns.ext
  intro a
  apply Subtype.ext
  rw [w.apply_transform h p (w.inc a.2) rfl,one_mul,inv_one,mul_one]
  rfl

theorem transform_mul (j : J) (p : Fixed V s Y π 50 x) (q : Fixed V s Y π 50 y)
    (r : Fixed V s Y π 50 (x*y)) :
    w.transform h j r = (w.transform h j p).comp (w.transform h j q) := by
  apply Columns.ext
  intro a
  apply Subtype.ext
  have t := w.apply_transform h q (j:=j) (v:=generator χ j a) (w.inc a.2) rfl
  rw [MonoidHom.comp_apply,w.apply_transform h p (w.next _ q.1 _ a.2) t,
    w.apply_transform h r (w.inc a.2) rfl]
  congr 1
  group

end Common

end BabaiDiameter.Columns
