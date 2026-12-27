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

theorem Exact.kernel [Group.IsSolvable q.ker] (e : Exact S (Y^40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card G) ≤ X)
    (size : log (Nat.card L) ≤ Y^10) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^Length.total X ≤ Y) :
    Layers.term (q.comp (first S ψ)).ker (Length.total X) = ⊥ :=
  trivial (generated S ψ large (small.trans le) size) large cost (graph_lift ψ a)
    (projection q _ (Length.end_subgroup small q.ker)) e.locality

theorem Exact.quotient [Group.IsSolvable q.ker] (e : Exact S (Y^40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card G) ≤ X)
    (size : log (Nat.card L) ≤ Y^10) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^Length.total X ≤ Y) :
    ∃ N : Subgroup (second S ψ).range, ∃ _ : N.Normal,
      Layers.term N (Length.total X) = ⊥ ∧
      ∃ β : P →* (second S ψ).range ⧸ N, Function.Surjective β ∧
        (∀ h, β (q (first S ψ h)) =
          QuotientGroup.mk' N ((second S ψ).rangeRestrict h)) ∧
        ∀ x ∈ S, ∃ v : (second S ψ).range, v.val = ψ x ∧ β (q x) = QuotientGroup.mk' N v := by
  obtain ⟨N,n,k,β,b,eq⟩ := factor (graph_lift ψ a).onto (second S ψ).rangeRestrict_surjective
    (e.kernel a small size large le cost)
  refine ⟨N,n,k,β,b,eq,?_⟩
  intro x hx
  obtain ⟨h,_,f,r⟩ := lift S ψ hx
  exact ⟨(second S ψ).rangeRestrict h,r,by rw [← f]; exact eq h⟩

end BabaiDiameter.Lifts
