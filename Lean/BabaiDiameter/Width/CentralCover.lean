import BabaiDiameter.Width.Products
import BabaiDiameter.Width.Budget

/-! All elements of a perfect subgroup are short when its images have short central lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

theorem central_cover [Finite H] {V : BallSystem H} {q : H →* P}
    (D : Subgroup H) [Group.IsPerfect D] (sn : 0 ≤ s)
    (size : log (Nat.card H) ≤ X) (large : 16 ≤ Y) (le : X ≤ Y)
    (c : q.ker ≤ Subgroup.center H) (lift : ∀ x : D, ∃ u ∈ V.sets s, q u = q x.val) :
    ∀ x ∈ D, x ∈ V.sets (s*Y^3) := by
  have small : log (Nat.card D) ≤ X :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr D.card_le_card_group)).trans size
  have a (x y : D) : D.subtype ⁅x,y⁆ ∈ V.sets (2*s+2*s) := by
    obtain ⟨u,hu,ex⟩ := lift x
    obtain ⟨v,hv,ey⟩ := lift y
    change ⁅x.val,y.val⁆ ∈ V.sets (2*s+2*s)
    rw [replace c ex ey]
    exact V.commutator sn sn hu hv
  exact fun x hx => V.mono (central_cost sn large le)
    (bounded D.subtype (by positivity) small a ⟨x,hx⟩)

theorem deep [Finite G] [Group.IsPerfect G] {V : BallSystem H}
    (p : H →* P) (e : G →* P) {l : ℕ} (size : log (Nat.card G) ≤ X)
    (large : 16 ≤ Y) (le : X ≤ Y) (cost : (4:ℝ)^l ≤ Y)
    (lift : Lifts.Lift V 1 p) (D : Subgroup P) (sub : ∀ x : G, e x ∈ D) :
    ∀ x : G, ∃ h ∈ V.sets (Y^10), h ∈ Layers.term (D.comap p) l ∧ p h = e x := by
  have one (x : G) : ∃ h ∈ V.sets 1, h ∈ D.comap p ∧ p h = e x := by
    obtain ⟨h,hh,k⟩ := lift (e x)
    exact ⟨h,hh,Subgroup.mem_comap.mpr (k.symm ▸ sub x),k⟩
  intro x
  obtain ⟨h,hh,k,eq⟩ := perfect (p:=p) (V:=V) (e:=e) zero_le_one size one l x
  exact ⟨h,V.mono (budget large le cost) hh,k,eq⟩

end BabaiDiameter.Width
