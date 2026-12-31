import BabaiDiameter.LogLog.FrozenRefinement
import BabaiDiameter.LogLog.Table

/-! Word length and the global right action on a normal abelian subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

theorem word_geometry [Nontrivial G] (adm : Admissible T) :
    ∃ l : G → ℝ, Geometry (wordBalls T) l := by
  let w (x : G) := ((SimpleGraph.mulCayley (T:Set G)).dist 1 x : ℝ)
  refine ⟨w,by simp [w],?_,fun _ => Nat.cast_nonneg _⟩
  intro x r pos
  simpa only [w,wordBalls,inv_one,one_mul] using
    (Vtlean.FiniteSimple.dist_iff adm.generates 1 x pos).symm

theorem Geometry.inv {V : BallSystem G} (d : Geometry V l) (g : G) : l g⁻¹ = l g := by
  have le (x : G) : l x⁻¹ ≤ l x :=
    (d.mem _ _ (d.nn x)).mp (V.inv ((d.mem _ _ (d.nn x)).mpr le_rfl))
  exact le_antisymm (le g) (by simpa only [inv_inv] using le g⁻¹)

theorem Geometry.conj {V : BallSystem G} (d : Geometry V l) (g x : G) :
    l (g⁻¹*x*g) ≤ l x + 2*l g := by
  linarith only [d.inv g,d.subadd g⁻¹ x,d.subadd (g⁻¹*x) g]

theorem additive_generators {W : Set G} (eq : Subgroup.closure W = B) :
    ∃ X : Set (Additive B), AddSubgroup.closure X = ⊤ ∧ ∀ x ∈ X, x.toMul.val ∈ W := by
  let S := B.subtype ⁻¹' W
  have inc : W ⊆ Set.range B.subtype := by
    intro x hx
    exact ⟨⟨x,eq ▸ Subgroup.subset_closure hx⟩,rfl⟩
  have gen : Subgroup.closure S = ⊤ := by
    apply Subgroup.map_injective B.subtype_injective
    rw [MonoidHom.map_closure,Set.image_preimage_eq_of_subset inc,eq,Subgroup.map_top,
      Subgroup.range_subtype]
  refine ⟨Additive.toMul ⁻¹' S,?_,fun _ hx => hx⟩
  rw [← Subgroup.toAddSubgroup_closure,gen,Subgroup.toAddSubgroup.map_top]

variable [C.Normal]

def orbitAction (C : Subgroup G) [C.Normal] (g : G) : Additive C →+ Additive C :=
  rightAction (MulAut.conjNormal g)

theorem orbitAction_mul (x : Additive C) (u v : G) :
    orbitAction C (u*v) x = orbitAction C v (orbitAction C u x) := by
  unfold orbitAction
  rw [map_mul]
  change Additive.ofMul ((MulAut.conjNormal (H:=C) u * MulAut.conjNormal (H:=C) v)⁻¹ x.toMul) = _
  rw [mul_inv_rev]
  rfl

theorem orbitAction_one (x : Additive C) : orbitAction C 1 x = x := by
  unfold orbitAction
  rw [map_one]
  change Additive.ofMul ((1 : MulAut C)⁻¹ x.toMul) = _
  rw [inv_one]
  rfl

theorem orbitAction_value (g : G) (x : Additive C) :
    (orbitAction C g x).toMul.val = g⁻¹*x.toMul.val*g := by
  change ((MulAut.conjNormal g)⁻¹ x.toMul).val = _
  rw [← map_inv,MulAut.conjNormal_apply,inv_inv]

end BabaiDiameter.LogLog.Frozen
