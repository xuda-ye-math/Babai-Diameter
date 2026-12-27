import BabaiDiameter.Summands.Central
import BabaiDiameter.Sharing.Remainder

/-! Minimum displacement limits all factors of a product quotient with short lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Sections
variable {T : ι → Type*} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  {D : Subgroup G} {S : Set ι} {F : BallSystem G} {r : ℝ}
open Matrix Blocks Detection Diagonal
variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {s Y X k b : ℝ}

open Real
attribute [local irreducible] Length.stretch
variable [Finite G] [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  [Group.IsSolvable q.ker]

theorem generated {U : Finset G} (reg : Regime k X) (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart F s (Length.stretch X) M) (p : Lower F s (Length.stretch X) M b)
    (g : Layers.Generating F U s X) (a : ∀ z, ∃ x ∈ U, q x = z) :
    (Nat.card ι:ℝ)*b ≤ 352 * Fintype.card I * log (2*Fintype.card I)^2 := by
  obtain ⟨J,m,W,c⟩ := Sharing.finite_actions reg na h p g a
  have pos : Nonempty I := h.model.dimension
  have low : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=I))
  have x := log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 2*(Fintype.card I:ℝ) by linarith)
  have y := log_le_log (zero_lt_one.trans_le low)
    (show (Fintype.card I:ℝ) ≤ 2*Fintype.card I by linarith)
  have l : log (Fintype.card I) ≤ 2*log (2*Fintype.card I)^2 := by
    nlinarith only [x,y,Vtlean.NonVN.half_le_log_two]
  linarith only [m,central na h p c,
    mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

theorem factors (reg : Regime k X) (small : log (Nat.card G) ≤ X)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart F s (Length.stretch X) M) (p : Lower F s (Length.stretch X) M b)
    (a : Lifts.Lift F s q) :
    (Nat.card ι:ℝ)*b ≤ 352 * Fintype.card I * log (2*Fintype.card I)^2 := by
  let H := spanBall F s
  let : Fintype H := Fintype.ofFinite _
  have := soluble_restrict (q:=q) H
  exact generated reg na (h.restrict H) (p.restrict H) (generates small h.start) (span_lift a)

end BabaiDiameter.Summands
