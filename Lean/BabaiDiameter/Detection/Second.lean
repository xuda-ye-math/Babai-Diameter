import BabaiDiameter.Lifts.Invisible
import BabaiDiameter.Detection.Limits
import BabaiDiameter.Columns.Words

/-! The column action detects the simple group or supplies short lifts in both kernels. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

theorem short_fixed (h : Columns.Setting V s Y D M e π χ)
    (sub : ∀ x ∈ S, Fixed V s Y π 10 x) {x : G} (hx : x ∈ ball S (Y^10)) :
    Fixed V s Y π 20 x := by
  have t : S ⊆ V.sets (s*Y^10) := fun x m => (sub x m).1
  have b := V.words (h.chart.nn _) (pow_nonneg h.chart.Ypos.le 10) t hx
  exact ⟨V.mono (le_of_eq (by ring)) b,
    (h.word_fixed sub (ball_mono (pow_le_pow_right₀ h.chart.one (by decide : 10 ≤ 40)) hx)).2⟩

end BabaiDiameter.Detection
