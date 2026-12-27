import BabaiDiameter.Expenses.Cyclic
import BabaiDiameter.Packing.Multiplicity

/-! The soluble cost bounds both the number of factors and the number of disjoint packets. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

variable [∀ i, Nontrivial (T i)] [∀ i, Finite (T i)] [Fintype ι] {a : ι → ℕ}
  {u : ((Σ i, Fin (a i)) → Five) →* (∀ i, T i)}

theorem combined (inj : Function.Injective u) (small : log (Nat.card (∀ i, T i)) ≤ X) :
    (Fintype.card ι:ℝ) + ∑ i, (a i:ℝ) ≤ 4*X := by
  have : IsSimpleGroup Five := simple
  have h := number T
  have t := number (fun _ : (Σ i, Fin (a i)) => Five)
  have w := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj))
  rw [Nat.card_eq_fintype_card (α:=ι)] at h
  simp only [Nat.card_sigma,Nat.card_fin,Nat.cast_sum] at t
  linarith only [w,small,h,t]

theorem combined_soluble [Group.IsSolvable f.ker] (inj : Function.Injective u)
    (l : Lifts.Lift F s f) (pay : SolubleBound F s U) :
    (Fintype.card ι:ℝ) + ∑ i, (a i:ℝ) ≤ 4*U := by
  have : IsSimpleGroup Five := simple
  have h := cyclic (a:=MonoidHom.id (∀ i, T i)) Function.injective_id l pay
  have t := cyclic (T:=fun _ : (Σ i, Fin (a i)) => Five) inj l pay
  rw [Nat.card_eq_fintype_card] at h
  simp only [Nat.card_sigma,Nat.card_fin,Nat.cast_sum] at t
  linarith only [h,t]

end BabaiDiameter.Expenses
