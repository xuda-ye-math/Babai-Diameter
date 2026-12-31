import BabaiDiameter.Sections.Simple
import BabaiDiameter.Phases.Support
import BabaiDiameter.Lifts.Invisible

/-! Soluble kernels and short generators survive passage to a suitable subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

theorem smaller [Finite G] (small : log (Nat.card G) ≤ X) (H : Subgroup G) :
    log (Nat.card H) ≤ X :=
  (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr H.card_le_card_group)).trans small

abbrev spanBall (V : BallSystem G) (s : ℝ) := Subgroup.closure (V.sets s : Set G)

theorem generates [Finite G] [Fintype (spanBall V s)]
    (small : log (Nat.card G) ≤ X) (sn : 0 ≤ s) :
    Layers.Generating (V.restrict (spanBall V s)) ((V.restrict (spanBall V s)).sets s) s X := by
  refine ⟨smaller small _,sn,Finset.Subset.refl _,?_⟩
  have e : ((V.restrict (spanBall V s)).sets s : Set (spanBall V s)) =
      (spanBall V s).subtype ⁻¹' (V.sets s : Set G) := Set.ext fun _ => V.mem_restrict
  rw [e]
  exact Subgroup.closure_preimage_eq_top _

end BabaiDiameter.Detection
