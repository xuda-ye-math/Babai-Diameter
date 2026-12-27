import BabaiDiameter.TransferCost.Subgroups
import BabaiDiameter.Centralizers.Reduction

/-! A single coefficient for both centralizer inequalities. -/
set_option autoImplicit false
namespace BabaiDiameter.CentralBounds
open Subgroup Matrix Blocks TransferCost ClassSize
open Real (log log_le_log log_nonneg log_pow exp)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G]
  {v : G → ℝ} {S : Finset G} {s U L C k X : ℝ} {b d m : ℕ}
  {M : G → Matrix (Fin d) (Fin d) ℂ} {N : G → Matrix (Fin m) (Fin m) ℂ}
attribute [local irreducible] Length.stretch

noncomputable def factor (b : ℕ) (C : ℝ) := (2+3*(b:ℝ))*(10^52*C) + (3+2*(b:ℝ))

theorem factor_large (cc : 1 ≤ C) (b : ℕ) : 1 ≤ factor b C := by
  unfold factor
  have p : 0 ≤ (2+3*(b:ℝ))*(10^52*C) := by positivity
  linarith only [p,Nat.cast_nonneg (α:=ℝ) b]

theorem combine (cc : 1 ≤ C) (b : ℕ) {u w : ℝ} (p : 0 ≤ u) (q : 0 ≤ w) :
    (2+3*(b:ℝ))*(10^52*C*w) + (3+2*(b:ℝ))*u ≤ factor b C*(u+w) := by
  unfold factor
  linarith only [show 0 ≤ (2+3*(b:ℝ))*(10^52*C)*u by positivity,
    show 0 ≤ (3+2*(b:ℝ))*w by positivity]

omit [IsSimpleGroup G] in
theorem weaken {a b : ℝ} (h : Centralizers.Estimate v s a) (e : a ≤ b) :
    Centralizers.Estimate v s b := by
  intro x hx
  obtain ⟨Y,n,c⟩ := h x hx
  exact ⟨Y,n.trans (Real.exp_le_exp.mpr e),c⟩

end BabaiDiameter.CentralBounds
