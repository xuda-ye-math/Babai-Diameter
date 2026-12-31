import BabaiDiameter.Partitions.Cost
import BabaiDiameter.Commuting.Plain

/-! Bounding the logarithmic cost of records taking values in a short commuting set. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G}

def Cap (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (U : ℝ) : Prop :=
  ∀ A : Finset G, A.Nonempty → (∀ x ∈ A, x ∈ axis D) →
    (∀ x ∈ A, Within V s Y 120 x) → log A.card ≤ U

end BabaiDiameter.Partitions
