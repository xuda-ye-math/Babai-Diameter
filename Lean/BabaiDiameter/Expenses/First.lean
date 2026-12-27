import BabaiDiameter.Expenses.Scale
import BabaiDiameter.Expenses.Charge
import BabaiDiameter.Packing.Multiplicity

/-! The product estimate under a displacement lower bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}
open Blocks Detection
attribute [local irreducible] Length.stretch
universe u
variable {T : ι → Type u} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  [Finite G] [Group.IsSolvable q.ker] [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

theorem first (bound : DegreeBound.{u} C) (cc : 1 ≤ C)
    (r : Regime k X) (small : log (Nat.card G) ≤ X)
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Chart F s (Length.stretch X) M)
    (move : ∀ x, Within F s (Length.stretch X) 200 x → x ≠ 1 →
      Motion.kappa (Fintype.card I) ≤ (M x-1).frobeniusNorm^2)
    (l : Lifts.Lift F s q) :
    log (Nat.card (∀ i, T i)) + log (Nat.factorial (Nat.card ι)) ≤ 10^12*C*Fintype.card I := by
  let : Fintype ι := Fintype.ofFinite _
  have : Nonempty I := h.model.dimension
  obtain ⟨a,p,u,inj⟩ := collect T
  have o := total r small na h (threshold h move) l inj
  have b := budget (by exact_mod_cast (Fintype.card_pos (α:=I))) (by positivity) o
  have dg (i) := upper bound (na i) Fintype.card_pos (each r small h l i (na i))
  have c := charge p cc dg le_rfl b.logarithm
  have cp : 0 ≤ C := zero_le_one.trans cc
  linarith only [c,mul_le_mul_of_nonneg_left b.small cp,
    mul_nonneg cp (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end BabaiDiameter.Expenses
