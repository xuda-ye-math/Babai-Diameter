import BabaiDiameter.Lifts.Local
import BabaiDiameter.Lifts.Factor

/-! A quotient detected by a homomorphism that is exact only on short words. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

open Vtlean.NonVN
variable [Finite G] [Finite L] {S : Finset G} {ψ : G → L} {q : G →* P}
  {X Y : ℝ}

theorem graph_lift (ψ : G → L) (a : ∀ z : P, ∃ x ∈ S, q x = z) :
    Lift (wordBalls (letters S ψ)) 1 (q.comp (first S ψ)) := by
  intro z
  obtain ⟨x,hx,rfl⟩ := a z
  obtain ⟨y,hy,e,_⟩ := lift S ψ hx
  exact ⟨y,subset_ball le_rfl hy,congrArg q e⟩

omit [Finite G] [Finite L] in
theorem image : (second S ψ).range = Subgroup.closure (ψ '' (S : Set G)) := by
  change ((MonoidHom.snd G L).comp (graph S ψ).subtype).range = _
  rw [← Subgroup.map_top,← Subgroup.map_map,Subgroup.map_top,Subgroup.range_subtype,
    graph,MonoidHom.map_closure,pairs,Set.image_image]
  rfl

end BabaiDiameter.Lifts
