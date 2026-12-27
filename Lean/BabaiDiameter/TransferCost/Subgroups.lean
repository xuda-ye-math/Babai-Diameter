import BabaiDiameter.TransferCost.Second

/-! Uniform short model estimates for arbitrary restriction subgroups. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
variable {H : Type u} [Group H] [Fintype H] [IsSimpleGroup H] {v : H → ℝ} {A : Finset H}
open Blocks Matrix
attribute [local irreducible] Length.stretch
variable {d : ℕ} {N : G → Matrix (Fin d) (Fin d) ℂ} {U τ : ℝ}

def Uniform (V : BallSystem G) (r U : ℝ) : Prop :=
  ∀ (D : Subgroup G) [Fintype D], Charges (V.restrict D) r U

variable [Finite G]

theorem first_uniform (degree : Expenses.DegreeBound.{u} C) (cc : 1 ≤ C)
    (reg : Regime k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V r (Length.stretch X) N)
    (move : ∀ x, Within V r (Length.stretch X) 200 x → x ≠ 1 →
      Motion.kappa d ≤ (N x-1).frobeniusNorm^2) :
    Uniform V r (10^52*C*d) := by
  intro D _
  apply first degree cc reg (Retention.restrict_size D sz) (c.restrict D)
  intro x hx ne
  exact move _ (V.mem_restrict.mp hx) (fun e => ne (Subtype.ext e))

theorem second_uniform (degree : Expenses.DegreeBound.{u} C) (cc : 1 ≤ C)
    (reg : Regime k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V r (Length.stretch X) N) (small : Commuting.Small V r (Length.stretch X) N τ)
    (lo : 0 ≤ τ) (hi : τ ≤ 1/20) : Uniform V r (10^52*C*(log X^6*(1+d*τ^2))) :=
  fun D _ => second degree cc reg (Retention.restrict_size D sz) (c.restrict D)
    (small.restrict D) lo hi

end BabaiDiameter.TransferCost
