import BabaiDiameter.Columns.Witness
import BabaiDiameter.Sections.Remainder

/-! The perfect part of the simultaneous kernel has a short central extension. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

def Captured (V : BallSystem G) (s Y : ℝ) (q : G →* P) (D : Subgroup G) : Prop :=
  ∀ x ∈ V.sets (s*Y^30), x ∈ q.ker → x ∈ centralizer (D : Set G) → x ∈ D

variable [Finite G] [Finite P]

theorem residual [D.Normal] {A : Subgroup P} [Group.IsPerfect A]
    (h : Columns.Setting V s Y D M e π χ) (w : Columns.Common V s Y D χ T R)
    (le : X ≤ Y) (small : log (Nat.card G) ≤ X) (size : log (Nat.card P) ≤ X)
    (gen : Layers.Controlled V (s*Y^40) D) (capture : Captured V s Y q D)
    (lift : ∀ z ∈ A, ∃ x, Fixed V s Y π 20 x ∧ w.action h x = 1 ∧ q x = z) :
    ∃ W : Subgroup G, W ≤ centralizer (D : Set G) ∧ Sections.Cover V q A (s*Y^26) W := by
  let K := {x | Fixed V s Y π 50 x ∧ w.action h x = 1}
  apply Sections.remainder (S:=K) h.chart.start (by linarith only [h.chart.large]) le
    small size (w.generates gen) capture
  · intro z hz
    obtain ⟨x,p,t,r⟩ := lift z hz
    exact ⟨x,p.1,⟨⟨h.chart.mono p.1 (by decide),p.2⟩,t⟩,r⟩
  · exact fun _ hx _ c => w.kernel h gen hx.1 hx.2 c
  · exact fun _ hx _ hy _ c => w.kernel_comm h gen hy.1 hy.2 c hx.1

end BabaiDiameter.Detection
