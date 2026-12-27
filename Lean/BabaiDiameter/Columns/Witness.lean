import BabaiDiameter.Columns.Kernel

/-! Short commutator witnesses for the second finite action. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

namespace Common
variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
include h w

theorem kernel_comm (gen : Layers.Controlled V (s*Y^40) D) (p : Fixed V s Y π 50 y)
    (t : w.action h y = 1) (c : x ∈ T) (q : Fixed V s Y π 50 z) :
    z*⁅y,x⁆ = ⁅y,x⁆*z :=
  h.toSystem.toAction.centralizes (h.chart.mono q.1 (by decide)) q.2 (w.kernel h gen p t c)
    (h.chart.mono (w.difference h p c).2 (by decide))

theorem witness (p : Fixed V s Y π 50 y) (t : w.action h y ≠ 1) :
    ∃ u, Within V s Y 70 u ∧ u ≠ 1 ∧
      (M u - 1).frobeniusNorm^2 ≤ 4*Blocks.weight e (fun i => w.action h y i ≠ 1) +
        Diagonal.tiny Y 20 := by
  have no : ¬∀ j, w.action h y j = 1 := fun k => t (funext k)
  obtain ⟨j,b⟩ := not_forall.mp no
  have f := mt (w.fixes h p j).mpr b
  push Not at f
  obtain ⟨x,c,z,d,m⟩ := f
  have a := w.big _ (w.next _ p.1 x c)
  have g := w.small x c
  have r := w.small z d
  have l := w.difference h p c
  have u := h.toSystem.test_support (h.pair a.1 a.2 r.1 r.2 (by decide) (by decide))
    (h.pair g.1 g.2 r.1 r.2 (by decide) (by decide)) (h.fixedOn l.1 l.2 (by decide))
    (fun i => w.action h y i ≠ 1) (fun i t => (w.fixes h p i).mp (not_not.mp t) _ c _ d) m
  exact ⟨⁅⁅y,x⁆,z⁆,h.chart.bracket l.2 r.2 (by decide) (by decide),u⟩

end Common

end BabaiDiameter.Columns
