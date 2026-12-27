import BabaiDiameter.Layers.Series

/-! A normally generated relation on all pairs of generators controls the whole commutator subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem test {S T : Set G} {N : Subgroup G} [N.Normal]
    (h : ∀ x ∈ S, ∀ y ∈ T, ⁅x,y⁆ ∈ N) : ⁅closure S,closure T⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have k : f.ker = N := QuotientGroup.ker_mk' _
  rw [← k,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,
    MonoidHom.map_closure,MonoidHom.map_closure,commutator_eq_bot_iff_le_centralizer,
    centralizer_closure]
  apply (closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff_commutator_eq_one'.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← map_commutatorElement,← MonoidHom.mem_ker,k]
  exact h x hx y hy

def pairs (S : Set G) : Set G := {z | ∃ x ∈ S, ∃ y ∈ S, ⁅x,y⁆ = z}

theorem normal_pairs {S : Set G} {W : Subgroup G} [W.Normal] (h : closure S = W) :
    normalClosure (pairs S) = ⁅W,W⁆ := by
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact commutator_mem_commutator (h ▸ subset_closure hx) (h ▸ subset_closure hy)
  · rw [← h]
    exact test fun x hx y hy => subset_normalClosure ⟨x,hx,y,hy,rfl⟩


end BabaiDiameter.Layers
