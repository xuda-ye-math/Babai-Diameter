import BabaiDiameter.Partitions.Restriction
import BabaiDiameter.Expenses.Second

/-! Soluble subgroup and product counts in the common scale of the diameter argument. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Selection Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G} {b : Fin (depth Y) → G}
variable [DecidableEq J] (h : Setting V s Y D M e π χ)
  (w : Common V s Y D χ T R)
variable {x y : G}

attribute [local irreducible] Length.stretch
variable [Finite G] {k X C : ℝ} (r : Regime k X)
  (sz : log (Nat.card G) ≤ X) (c : Chart V s (Length.stretch X) M)
include r sz c

theorem unweighted : Expenses.SolubleBound V s (10^15*Fintype.card I) :=
  fun W _ _ a sub mem => (subgroup r sz c W a sub mem).1

variable (p : Commuting.Small V s (Length.stretch X) M τ) (lo : 0 ≤ τ) (hi : τ ≤ 1/20)
include p lo hi

theorem weighted :
    Expenses.SolubleBound V s (10^27*log X^3*(1+Fintype.card I*τ^2)) := by
  intro W _ A a sub mem
  apply ((subgroup r sz c W a sub mem).2 τ p lo hi).trans
  rw [Length.logarithm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [pow_nonneg r.log_pos.le 3]

universe u
theorem product {ι : Type*} {T : ι → Type u} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
    [Group.IsSolvable q.ker] [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (bound : Expenses.DegreeBound.{u} C) (cc : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i)) (l : Lifts.Lift V s q) :
    log (Nat.card (∀ i, T i)) + log (Nat.factorial (Nat.card ι)) ≤
      10^52*C*log X^5*(1+Fintype.card I*τ^2) := by
  apply (Expenses.second bound cc r sz na c l (weighted r sz c p lo hi)).trans_eq
  ring

end BabaiDiameter.Partitions
