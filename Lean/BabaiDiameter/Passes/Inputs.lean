import BabaiDiameter.PrimitiveAction.Structure
import BabaiDiameter.Expenses.Degree
import BabaiDiameter.Bounds.SmallOrder

/-! Uniform bounds needed for a single passage to larger permutation degrees. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

def OuterIndex (b : ℕ) : Prop :=
  ∀ (L : Type u) [Group L] [Finite L] [IsSimpleGroup L],
    ¬ IsMulCommutative L → ((inn L).index:ℝ) ≤ (2 + log (Nat.card L))^b

structure Estimates (X Z : ℝ) : Prop where
  large : 6*X ≤ Z
  outer : ∀ (L : Type u) [Group L] [Finite L] [IsSimpleGroup L], ¬ IsMulCommutative L →
    log (Nat.card L) ≤ X → 3*((inn L).index:ℝ) ≤ Z
  bound : ∀ (L : Type u) [Group L] [Finite L] [IsSimpleGroup L], ¬ IsMulCommutative L →
    log (Nat.card L) ≤ X → ∀ d : ℕ, (d:ℝ) ≤ 2*X →
      (Sections.Degree L d ∨ log (Nat.card L) ≤ 4*log d^2) → Coordinates.Limit L Z

theorem small_limit [Finite G] [IsSimpleGroup G] {C : ℝ} {a : ℕ}
    (na : ¬ IsMulCommutative G) (h : 1 ≤ X) (c : 0 ≤ C)
    (s : log (Nat.card G) ≤ C*log X^2) (b : 10^17*Real.sqrt C ≤ a) :
    Coordinates.Limit G (X^a) := by
  intro A g
  have p := (Nat.cast_pos (α:=ℝ)).mpr (Vtlean.FiniteSimple.diam_pos g)
  apply (Real.log_le_log_iff p (by positivity : 0 < X^a)).mp
  rw [log_pow]
  exact (small_order na g h c s).trans (mul_le_mul_of_nonneg_right b (log_nonneg h))

end BabaiDiameter.Passes
