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

end BabaiDiameter.Detection
