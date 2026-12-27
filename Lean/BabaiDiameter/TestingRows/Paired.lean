import BabaiDiameter.TestingRows.Adjoint

/-! Two applications of column detection recover the entire conjugation pairing. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]
variable {b : Fin (depth Y) → G}
variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)

variable [D.Normal] (t : Samples V s Y D π χ T b)
  (p : Fixed V s Y π 50 x) (q : Fixed V s Y π 50 y)
  (eq : ∀ a c, ⁅x*b a*x⁻¹,b c⁆ = ⁅y*b a*y⁻¹,b c⁆)
include w h t p q eq

theorem first (a) (j : J) : column χ j T (x*b a*x⁻¹) = column χ j T (y*b a*y⁻¹) := by
  have s := t.short a
  exact t.determines _ (conjugated w h p.1 s.1 s.2) _ (conjugated w h q.1 s.1 s.2) j
    (fun c => congrArg (χ j) (eq a c))

theorem other (a : z ∈ T) (j : J) :
    column χ j T (x⁻¹*z*x) = column χ j T (y⁻¹*z*y) := by
  have c := w.small _ a
  have r := h.chart.mono c.2 (by decide : 56 ≤ 65)
  have l := inverse_conj h p.1 c.1 r
  have u := inverse_conj h q.1 c.1 r
  apply t.determines _ (row w h l.1 l.2) _ (row w h u.1 u.2)
  intro i
  have v : χ j ⁅x*b i*x⁻¹,z⁆ = χ j ⁅y*b i*y⁻¹,z⁆ :=
    congrFun (first w h t p q eq i j) ⟨z,a⟩
  have m := t.short i
  rw [adjoint h p m.1 m.2 c.1 r,adjoint h q m.1 m.2 c.1 r] at v
  exact inv_injective v

theorem agree (a : z ∈ T) (j : J) :
    column χ j T (x*z*x⁻¹) = column χ j T (y*z*y⁻¹) := by
  have c := w.small _ a
  have r := h.chart.mono c.2 (by decide : 56 ≤ 65)
  funext i
  have l := w.small _ i.2
  have u := h.chart.mono l.2 (by decide : 56 ≤ 65)
  unfold column
  rw [adjoint h p c.1 r l.1 u,adjoint h q c.1 r l.1 u]
  exact congrArg Inv.inv (congrFun (other w h t p q eq i.2 j) ⟨z,a⟩)

theorem automorphism : w.action h x = w.action h y := by
  funext j
  have e : (w.action h x j).toMonoidHom = (w.action h y j).toMonoidHom := by
    apply Columns.ext
    intro a
    apply Subtype.ext
    exact (w.act h p (w.inc a.2) rfl).trans
      ((agree w h t p q eq a.2 j).trans (w.act h q (w.inc a.2) rfl).symm)
  exact MulEquiv.ext (fun v => DFunLike.congr_fun e v)

end BabaiDiameter.TestingRows
