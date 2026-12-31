import BabaiDiameter.LogLog.DepthNormalizerActions

/-! Each element of the common kernel agrees on every part with a
member of the transitive group. Hence the kernel has no greater
derived length than the transitive group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Normalizer
open Subgroup Equiv
open scoped commutatorElement
variable {J : Type} {V K L : Subgroup (Perm J)} {y : J} {l : ℕ}

private theorem local_action {A : Set J} (pres : K ≤ keep A)
    (realize : ∀ g ∈ K, ∃ u ∈ V, u ∈ keep A ∧ ∀ z ∈ A, u z = g z)
    (done : Layers.term V l = ⊥) :
    ∀ g ∈ Layers.term K l, ∀ z ∈ A, g z = z := by
  let W := V ⊓ keep A
  let p := (restrict A).comp (inclusion pres)
  let q := (restrict A).comp (inclusion (show W ≤ keep A from inf_le_right))
  have sub : p.range ≤ q.range := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,hu,stable,agree⟩ := realize _ g.property
    refine ⟨⟨u,hu,stable⟩,Perm.ext (fun z => Subtype.ext ?_)⟩
    exact agree _ z.property
  have cut : Layers.term q.range l = ⊥ := by
    apply (term_range _ _).mpr
    intro u hu
    have one : u.val ∈ Layers.term V l := Layers.mono (show W ≤ V from inf_le_left) l hu
    rw [done,mem_bot] at one
    rw [show u = 1 from Subtype.ext one,map_one]
  have fin := bot_unique ((Layers.mono sub l).trans cut.le)
  intro g hg
  have eq := (term_range p _).mp fin ⟨g,Layers.le K l hg⟩ hg
  exact restrict_one (u := ⟨g,pres (Layers.le K l hg)⟩) eq

theorem common_kernel (trans : ∀ z : J, ∃ v ∈ V, v y = z)
    (norm : K ≤ normalizer (V:Set (Perm J))) (nv : V ≤ normalizer (L:Set (Perm J)))
    (parts_fixed : ∀ z, K ≤ keep (block L z))
    (pointwise : ∀ g ∈ K, ∀ z ∈ block L y, g z = z)
    (done : Layers.term V l = ⊥) :
    Layers.term K l = ⊥ := by
  apply bot_unique
  intro g hg
  apply mem_bot.mpr
  apply Perm.ext
  intro z
  obtain ⟨v,hv,rfl⟩ := trans z
  let A := block L (v y)
  have realize (x : Perm J) (hx : x ∈ K) :
      ∃ u ∈ V, u ∈ keep A ∧ ∀ t ∈ A, u t = x t := by
    have inside : ⁅x,v⁆ ∈ V := by
      rw [commutatorElement_def]
      exact V.mul_mem ((mem_normalizer_iff.mp (norm hx) v).mp hv) (V.inv_mem hv)
    have agree (t : J) (ht : t ∈ A) : ⁅x,v⁆ t = x t := by
      change t ∈ block L (v y) at ht
      rw [← move_block (nv hv)] at ht
      obtain ⟨a,ha,rfl⟩ := ht
      rw [commutatorElement_def,Perm.mul_apply,Perm.mul_apply,Perm.mul_apply]
      have eq : v⁻¹ (v a) = a := by simp
      rw [eq,pointwise x⁻¹ (K.inv_mem hx) a ha]
    have stay : ⁅x,v⁆ (v y) ∈ block L (v y) := by
      rw [agree _ (refl L (v y))]
      exact ((parts_fixed (v y) hx) (v y)).mpr (refl L (v y))
    exact ⟨_,inside,preserve_block (nv inside) stay,agree⟩
  exact local_action (parts_fixed (v y)) realize done g hg (v y) (refl L (v y))

end BabaiDiameter.LogLog.Depth.Normalizer
