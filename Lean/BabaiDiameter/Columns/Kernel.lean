import BabaiDiameter.Columns.Automorphism

/-! Detecting the kernel of a column action using the common testing window. -/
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

omit [DecidableEq J] in
theorem generates (w : Common V s Y D χ T R) (p : Layers.Controlled V (s*Y^40) D) :
    Subgroup.closure T = D := by
  obtain ⟨K,g,sub⟩ := p
  apply le_antisymm ((Subgroup.closure_le D).mpr (fun a r => (w.small a r).1))
  have t : K ⊆ T := fun x m => w.initial x (g ▸ (subset_closure m : x ∈ Subgroup.closure K)) (sub m)
  exact g.ge.trans (closure_mono t)

include h w

theorem fixes (p : Fixed V s Y π 50 y) (j : J) :
    w.action h y j = 1 ↔ ∀ x ∈ T, ∀ z ∈ T, χ j ⁅y*x*y⁻¹,z⁆ = χ j ⁅x,z⁆ := by
  constructor
  · intro f x a z b
    have r := w.act h p (j:=j) (v:=generator χ j (⟨x,a⟩ : T)) (w.inc a) rfl
    rw [f,MulAut.one_apply] at r
    exact congrFun r.symm ⟨z,b⟩
  intro eq
  have r : (w.action h y j).toMonoidHom = MonoidHom.id _ := by
    apply Columns.ext
    intro a
    apply Subtype.ext
    exact (w.act h p (w.inc a.2) rfl).trans (funext fun b => eq _ a.2 _ b.2)
  exact MulEquiv.ext (fun v => DFunLike.congr_fun r v)

theorem difference (p : Fixed V s Y π 50 y) (c : x ∈ T) :
    ⁅y,x⁆ ∈ D ∧ Within V s Y 58 ⁅y,x⁆ := by
  have a := w.big _ (w.next _ p.1 x c)
  have b := w.small x c
  exact ⟨D.mul_mem a.1 (D.inv_mem b.1),h.chart.bracket p.1 b.2 (by decide) (by decide)⟩

theorem kernel (gen : Layers.Controlled V (s*Y^40) D) (p : Fixed V s Y π 50 y)
    (t : w.action h y = 1) (c : x ∈ T) : ⁅y,x⁆ ∈ axis D := by
  have m := w.difference h p c
  refine ⟨m.1,?_⟩
  rw [← w.generates gen,centralizer_closure]
  apply mem_centralizer_iff.mpr
  intro z d
  have a := w.big _ (w.next _ p.1 x c)
  have b := w.small x c
  have r := w.small z d
  symm
  apply (h.toSystem.commute (h.pair m.1 m.2 r.1 r.2 (by decide) (by decide))).mpr
  intro j
  have e := (w.fixes h p j).mp (congrFun t j) _ c _ d
  have s := h.toSystem.difference (h.pair a.1 a.2 r.1 r.2 (by decide) (by decide))
    (h.pair b.1 b.2 r.1 r.2 (by decide) (by decide)) (h.fixedOn m.1 m.2 (by decide)) j
  rw [e,mul_inv_cancel] at s
  exact s

end Common

end BabaiDiameter.Columns
