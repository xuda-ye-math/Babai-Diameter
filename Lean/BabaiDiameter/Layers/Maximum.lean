import BabaiDiameter.Layers.Join

/-! Maximizing a normal subgroup of class at most two forces all eligible commuting layers into it. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

variable [Finite G] (U : Subgroup G) (P : Subgroup G → Prop)

theorem maximal_layer (base : P ⊥) (stable : ∀ D W, P D → P W → P (D ⊔ W)) :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ U ∧ Two D ∧ P D ∧
    ∀ (W : Subgroup G), W.Normal → W ≤ U → W ≤ centralizer (D : Set G) →
      ∀ l, term W l = ⊥ → (∀ i < l, P (term W i)) → W ≤ D := by
  let A := {D : Subgroup G | D.Normal ∧ D ≤ U ∧ Two D ∧ P D}
  have ne : A.Nonempty := ⟨⊥,inferInstance,bot_le,two_bot,base⟩
  obtain ⟨D,h,top⟩ := (Set.toFinite A).exists_maximal ne
  obtain ⟨n,d,a,p⟩ := h
  refine ⟨D,n,d,a,p,?_⟩
  intro W nw sub comm l endAt ok
  apply backward (W:=W) (l:=l) (endAt.le.trans bot_le)
  intro i hi next
  have inn := (le W i).trans comm
  have t := a.extend (of_step inn next) inn
  have inA : D ⊔ term W i ∈ A :=
    ⟨inferInstance,sup_le d ((le W i).trans sub),t,stable _ _ p (ok i hi)⟩
  exact le_sup_right.trans (top inA le_sup_left)

theorem self_centralizing [Group.IsSolvable G] :
    ∃ D : Subgroup G, D.Normal ∧ Two D ∧ centralizer (D : Set G) ≤ D := by
  obtain ⟨D,n,_,a,_,maximal⟩ :=
    maximal_layer (⊤ : Subgroup G) (fun _ => True) trivial (fun _ _ _ _ => trivial)
  obtain ⟨l,done⟩ := of_soluble (centralizer (D : Set G))
  exact ⟨D,n,a,maximal _ inferInstance le_top le_rfl l done (fun _ _ => trivial)⟩


end BabaiDiameter.Layers
