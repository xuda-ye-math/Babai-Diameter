import BabaiDiameter.Detection.Residual
import BabaiDiameter.Blocks.Witness

/-! Minimum displacement forces large moved weight in both finite actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

structure Lower (V : BallSystem G) (s Y : ℝ) (M : G → Matrix I I ℂ) (b : ℝ) : Prop where
  large : 2 ≤ b
  move : ∀ x, Within V s Y 200 x → x ≠ 1 → b ≤ (M x-1).frobeniusNorm^2

variable {b : ℝ} (p : Lower V s Y M b)

omit [DecidableEq J] in
theorem Lower.restrict (p : Lower V s Y M b) (H : Subgroup G) [Fintype H] :
    Lower (V.restrict H) s Y (fun x => M x) b :=
  ⟨p.large,fun _ a n => p.move _ (V.mem_restrict.mp a) (fun e => n (Subtype.ext e))⟩

omit [DecidableEq J] in
theorem Lower.basis (p : Lower V s Y M b) {U : Matrix I I ℂ} (u : U ∈ Matrix.unitaryGroup I ℂ) :
    Lower V s Y (fun x => Diagonal.coord U (M x)) b := by
  refine ⟨p.large,fun x hx ne => ?_⟩
  rw [Blocks.frob_coord u]
  exact p.move _ hx ne

variable (h : Columns.Setting V s Y D M e π χ) {x : G}
include h p

theorem moved (a : Within V s Y 90 x) (ne : π x ≠ 1) :
    b ≤ 8 * Blocks.weight e (fun j => π x j ≠ j) := by
  obtain ⟨y,_,_,n,m,t⟩ := h.toSystem.toAction.witness a ne
  linarith only [t,p.move _ (h.chart.mono m (by decide)) n,p.large,h.chart.strict (by decide : 0 < 20)]

theorem changed (w : Columns.Common V s Y D χ T R)
    (a : Fixed V s Y π 50 x) (ne : w.action h x ≠ 1) :
    b ≤ 8 * Blocks.weight e (fun j => w.action h x j ≠ 1) := by
  obtain ⟨y,m,n,t⟩ := w.witness h a ne
  linarith only [t,p.move _ (h.chart.mono m (by decide)) n,p.large,h.chart.strict (by decide : 0 < 20)]

end BabaiDiameter.Detection
