import BabaiDiameter.Layers.Maximum
import BabaiDiameter.Layers.Words

/-! One short normal subgroup captures all short elements of the soluble kernel that centralize it. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem mono {W U : Subgroup G} (sub : W ≤ U) (i : ℕ) : term W i ≤ term U i := by
  induction i with
  | zero => exact sub
  | succ i ih => rw [succ,succ]; exact commutator_mono ih ih

theorem central [Finite G] {B : BallSystem G} {S : Finset G} {s X r t : ℝ}
    (a : Generating B S s X) (U : Subgroup G) [U.Normal] {l : ℕ}
    (endAt : term U l = ⊥) (hr : 0 ≤ r) (fit : 4^l * (r + 2*overhead s X) ≤ t) :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ U ∧ Two D ∧ Controlled B t D ∧
      ∀ x ∈ B.sets r, x ∈ U → x ∈ centralizer (D : Set G) → x ∈ D := by
  obtain ⟨D,n,d,two,ok,best⟩ :=
    maximal_layer U (Controlled B t) Controlled.bot (fun _ _ => Controlled.sup)
  refine ⟨D,n,d,two,ok,?_⟩
  intro x hx hU hc
  let W := normalClosure ({x} : Set G)
  have sub : W ≤ U := normalClosure_le_normal (Set.singleton_subset_iff.mpr hU)
  have comm : W ≤ centralizer (D : Set G) :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr hc)
  have termW : term W l = ⊥ := bot_unique ((mono sub l).trans endAt.le)
  have cost : Controlled B (overhead s X + r) W :=
    a.closure_cost hr (Set.singleton_subset_iff.mpr hx)
  apply best W inferInstance sub comm l termW _ (subset_normalClosure (Set.mem_singleton x))
  intro i hi
  exact a.bound (add_nonneg (overhead_nn a.pos) hr) cost hi.le (by
    rw [show overhead s X + r + overhead s X = r + 2*overhead s X by ring]
    exact fit)


end BabaiDiameter.Layers
