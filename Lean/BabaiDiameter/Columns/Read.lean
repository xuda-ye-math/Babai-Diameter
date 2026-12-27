import BabaiDiameter.Columns.Generators

/-! Extension to the larger window followed by reading the conjugated coordinates. -/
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

noncomputable def extend (w : Common V s Y D χ T R) (j : J) :=
  (w.bridge j).choose.symm

theorem from_large (w : Common V s Y D χ T R) {v : colGroup χ j T}
    (a : x ∈ R) (eq : v.val = column χ j T x) :
    w.extend j v = generator χ j (⟨x,a⟩ : R) := by
  let E := (w.bridge j).choose
  apply E.injective
  change E (E.symm v) = _
  rw [E.apply_symm_apply]
  apply Subtype.ext
  exact eq.trans ((w.bridge j).choose_spec (generator χ j (⟨x,a⟩ : R))).symm

def back (w : Common V s Y D χ T R) (p : Within V s Y 50 y) (a : T) : R :=
  ⟨y⁻¹*a*y,by simpa only [inv_inv] using w.next y⁻¹ (V.inv p) a a.2⟩

noncomputable def raw (w : Common V s Y D χ T R) (j : J) (p : Fixed V s Y π 50 y) :=
  (readAt χ j (w.back p.1)).comp (w.extend j).toMonoidHom

variable [DecidableEq J] (h : Setting V s Y D M e π χ)
include h w

theorem formula (p : Fixed V s Y π 50 y) {v : colGroup χ j T}
    (a : x ∈ R) (eq : v.val = column χ j T x) :
    w.raw j p v = column χ j T (y*x*y⁻¹) := by
  change (w.extend j v).val ∘ w.back p.1 = _
  rw [w.from_large a eq]
  funext i
  have c := (w.back p.1 i).2
  have b := h.pair (w.big x a).1 (w.big x a).2 (w.big _ c).1 (w.big _ c).2
    (by decide) (by decide)
  have f := b.conjugate h.toSystem.toAction (p.mono h.toSystem.toAction (by decide))
  have q : y*(w.back p.1 i).val*y⁻¹ = i.val := by
    change y*(y⁻¹*i.val*y)*y⁻¹ = i.val
    group
  rw [q] at f
  exact congrArg (χ j) f.symm

end Common

end BabaiDiameter.Columns
