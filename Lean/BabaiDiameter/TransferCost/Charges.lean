import BabaiDiameter.TransferCost.Exclusion
import BabaiDiameter.Partitions.Soluble

/-! A common allowance for the soluble fibre and a visible semisimple section. -/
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

structure Charges (V : BallSystem G) (r U : ℝ) : Prop where
  soluble : Expenses.SolubleBound V r U
  product : ∀ {I : Type u} {F : I → Type u} [∀ i, Group (F i)] [Finite I]
    [∀ i, Finite (F i)] [∀ i, IsSimpleGroup (F i)],
    (∀ i, ¬ IsMulCommutative (F i)) → Lifted V r (∀ i, F i) →
    log (Nat.card (∀ i, F i)) + log (Nat.factorial (Nat.card I)) ≤ U

variable {U : ℝ}

omit [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] in
theorem Charges.fibre (c : Charges V r U) (sn : 0 ≤ s) (le : s+s ≤ r)
    (q : G →* MulAut (∀ i, T i)) [Group.IsSolvable q.ker] :
    log (Records.fibre V q s).card ≤ U :=
  c.soluble q.ker _ (Finset.card_pos.mp (fibre_pos _ _ sn))
    (fun _ m => V.mono le (fibre_mem.mp m).1) (fun _ m => (fibre_mem.mp m).2)

theorem Charges.section_bound (c : Charges V r U) (na : ∀ i, ¬ IsMulCommutative (T i))
    (l : Lifted V t (∀ i : M, T i)) (le : t ≤ r) : amount T M ≤ U :=
  c.product (F:=fun i : M => T i) (fun i => na i) (l.mono le)

end BabaiDiameter.TransferCost
