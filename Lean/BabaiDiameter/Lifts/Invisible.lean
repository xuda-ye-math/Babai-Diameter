import BabaiDiameter.Lifts.Deep

/-! The undetected perfect factors have short lifts in the local kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

open Vtlean.NonVN
variable [Finite G] [Finite L] {S : Finset G} {ψ : G → L} {q : G →* P}
  {X Y : ℝ} {l : ℕ} {N : Subgroup (second S ψ).range} [N.Normal]
  {β : P →* (second S ψ).range ⧸ N}

theorem Exact.detect [Group.IsSolvable q.ker] (e : Exact S (Y^40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card G) ≤ X)
    (size : log (Nat.card L) ≤ Y^10) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^Length.total X ≤ Y) :
    ∃ N : Subgroup (second S ψ).range, ∃ _ : N.Normal,
      ∃ β : P →* (second S ψ).range ⧸ N, Detected S ψ q (Length.total X) N β := by
  obtain ⟨N,n,h,β,b,eq,_⟩ := e.quotient a small size large le cost
  exact ⟨N,n,β,h,b,eq⟩

theorem Detected.on_letters (d : Detected S ψ q l N β) (x : G) (hx : x ∈ S) :
    ∃ u : (second S ψ).range, u.val = ψ x ∧ β (q x) = QuotientGroup.mk' N u := by
  obtain ⟨h,_,f,r⟩ := lift S ψ hx
  exact ⟨(second S ψ).rangeRestrict h,r,by rw [← f]; exact d.equal h⟩

theorem Detected.invisible [Finite P] (d : Detected S ψ q l N β) (e : Exact S (Y^40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card P) ≤ X)
    (large : 16 ≤ Y) (le : X ≤ Y) (cost : (4:ℝ)^l ≤ Y)
    (A : Subgroup P) [Group.IsPerfect A] (sub : A ≤ β.ker) :
    ∀ z ∈ A, ∃ x ∈ ball S (Y^10), q x = z ∧ ψ x = 1 := by
  intro z hz
  obtain ⟨x,hx,t,y,hy,k⟩ := d.deep e a small large le cost A ⊥
    (fun _ h => Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp (sub h))) z hz
  change y ∈ Layers.term (QuotientGroup.mk' N).ker l at hy
  rw [QuotientGroup.ker_mk',d.endAt,Subgroup.mem_bot] at hy
  exact ⟨x,hx,t,k.symm.trans (congrArg Subtype.val hy)⟩

end BabaiDiameter.Lifts
