import BabaiDiameter.Width.Products
import BabaiDiameter.Width.Budget

/-! All elements of a perfect subgroup are short when its images have short central lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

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
