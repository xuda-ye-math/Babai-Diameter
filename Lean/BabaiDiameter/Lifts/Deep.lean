import BabaiDiameter.Width.CentralCover

/-! Perfect subgroups lift deep into the image of an exact local action. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

open Vtlean.NonVN
variable [Finite G] [Finite L] [Finite P] {S : Finset G} {ψ : G → L} {q : G →* P}
  {X Y : ℝ} {l : ℕ} {N : Subgroup (second S ψ).range} [N.Normal]
  {β : P →* (second S ψ).range ⧸ N}

structure Detected (S : Finset G) (ψ : G → L) (q : G →* P) (l : ℕ)
    (N : Subgroup (second S ψ).range) [N.Normal] (β : P →* (second S ψ).range ⧸ N) : Prop where
  endAt : Layers.term N l = ⊥
  onto : Function.Surjective β
  equal : ∀ h, β (q (first S ψ h)) = QuotientGroup.mk' N ((second S ψ).rangeRestrict h)

theorem Detected.deep (d : Detected S ψ q l N β) (e : Exact S (Y^40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card P) ≤ X)
    (large : 16 ≤ Y) (le : X ≤ Y) (cost : (4:ℝ)^l ≤ Y)
    (A : Subgroup P) [Group.IsPerfect A] (B : Subgroup ((second S ψ).range ⧸ N))
    (sub : ∀ x ∈ A, β x ∈ B) :
    ∀ z ∈ A, ∃ x ∈ ball S (Y^10), q x = z ∧
      ∃ y ∈ Layers.term (B.comap (QuotientGroup.mk' N)) l, y.val = ψ x := by
  have size := (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr A.card_le_card_group)).trans small
  intro z hz
  obtain ⟨g,hg,m,eq⟩ := Width.deep _ A.subtype size large le cost (graph_lift ψ a) (B.comap β)
    (fun x => sub x x.property) ⟨z,hz⟩
  have k := derived (p:=q.comp (first S ψ)) (r:=(second S ψ).rangeRestrict)
    β d.equal B l
  have y : 1 ≤ Y := by linarith
  have p : 0 ≤ Y := zero_le_one.trans y
  refine ⟨_,projects (by positivity : 0 ≤ Y^10) hg,eq,(second S ψ).rangeRestrict g,
    k ⟨g,m,rfl⟩,?_⟩
  exact (e.check (ball_mono (pow_le_pow_right₀ y (by decide : 10 ≤ 40)) hg)).symm

end BabaiDiameter.Lifts
