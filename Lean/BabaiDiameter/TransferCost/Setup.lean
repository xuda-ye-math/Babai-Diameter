import BabaiDiameter.TransferCost.Allowance

/-! The coordinate threshold and short lifts at the two polynomial radii. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)]

structure Setup (C X L : ℝ) (V : BallSystem G) (s : ℝ)
    (q : G →* MulAut (∀ i, T i)) : Prop where
  param : Params.{u} C X L
  sn : 0 ≤ s
  na : ∀ i, ¬ IsMulCommutative (T i)
  sz : log (Nat.card (∀ i, T i)) ≤ X
  gen : closure ((base V q).sets (L*s) : Set (∀ i, T i)) = ⊤

def selected (C X a : ℝ) (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (t : ℝ) :
    Set ι := {i | Large C X (T i) ∧ log ((point V q i).sets t).card ≤ a*log (Nat.card (T i))}

namespace Setup
variable (h : Setup C X L V s q)
include h

theorem pos : 0 ≤ L := zero_le_one.trans h.param.one

theorem inc : L*s ≤ L^2*s := mul_le_mul_of_nonneg_right
  (le_self_pow₀ h.param.one (by decide)) h.sn

theorem point_gen (i : ι) :
    closure ((point V q i).sets (L^2*s) : Set (T i)) = ⊤ :=
  top_unique ((generates h.gen i).ge.trans
    (Subgroup.closure_mono (Finset.coe_subset.mpr ((point V q i).mono h.inc))))

theorem letters [Fintype (T i)] :
    Admissible ((point V q i).sets (L^2*s)) :=
  (point V q i).admissible (mul_nonneg (sq_nonneg _) h.sn) (Finset.Subset.refl _) (h.point_gen i)

variable [∀ i, IsSimpleGroup (T i)]

theorem low (v : Large C X (T i)) : log X ≤ log ((point V q i).sets (L^2*s)).card := by
  apply point_volume h.gen (mul_nonneg h.pos h.sn) h.param.xpos (h.param.volume v)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h.param.linear,h.param.big] : X ≤ L) h.pos) h.sn

theorem small (v : ¬ Large C X (T i)) (y : T i) :
    y ∈ (point V q i).sets (L^3*s) := by
  have z := Coordinates.full (h.param.small _ (h.na i) (size_one h.sz i) v)
    (mul_nonneg (sq_nonneg L) h.sn) h.pos (h.point_gen i) y
  rwa [← mul_assoc,← pow_succ'] at z

end Setup

end BabaiDiameter.TransferCost
