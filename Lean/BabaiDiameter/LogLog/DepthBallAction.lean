import BabaiDiameter.LogLog.DepthBallKernel

/-! Apply the stabilizer estimate to the action on all fine parts,
then restrict the assertion to one orbit of the coarser group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Ball
open Equiv Subgroup Normalizer Real

private theorem term_subgroup {G : Type} [Group G] {Φ B : Subgroup G}
    (le : B ≤ Φ) (i : ℕ) :
    Layers.term (B.subgroupOf Φ) i = (Layers.term B i).subgroupOf Φ := by
  apply Subgroup.map_injective Φ.subtype_injective
  rw [Layers.map,map_subgroupOf_eq_of_le le,
    map_subgroupOf_eq_of_le ((Layers.le B i).trans le)]

private theorem image_soluble {G : Type} [Group G] {B : Subgroup G} {τ : ℕ}
    (done : Layers.term B τ = ⊥) : Group.IsSolvable B := by
  refine ⟨τ,?_⟩
  exact (map_eq_bot_iff_of_injective _ B.subtype_injective).mp ((Layers.inside B τ).trans done)

private theorem image_norm {G T : Type} [Group G] [Group T]
    {Φ W B : Subgroup G} (f : Φ →* T) (norm : B ≤ normalizer (W:Set G)) :
    (B.subgroupOf Φ).map f ≤ normalizer ((W.subgroupOf Φ).map f : Set T) := by
  have h : B.subgroupOf Φ ≤ normalizer ((W.subgroupOf Φ) : Set Φ) :=
    (Subgroup.comap_mono (f := Φ.subtype) norm).trans (le_normalizer_comap Φ.subtype)
  exact (map_mono h).trans (le_normalizer_map f)

private theorem parts_statement {P : ℝ} (large : 10 ≤ P) (a : ℕ) : Statement P a := by
  intro J finite V B y trans norm fix sol done size
  exact normalizer_bound V B y trans norm fix done large size

variable {J : Type} [Finite J] {Φ B : Subgroup (Perm J)}
  {h τ i a : ℕ} {P : ℝ} {y : J}

theorem stabilizer (done : Layers.term Φ τ = ⊥)
    (large : 10 ≤ P) (dim : (Nat.card J:ℝ) ≤ P) (ap : 1 ≤ a)
    (it : 3*a+Length.total (10*(1+log P)^2) ≤ i)
    (sub : B ≤ Φ) (fixed : ∀ b ∈ B, b y = y) :
    ∀ u ∈ Layers.term B i, AtLevel Φ a y h u := by
  let L := Layers.term Φ h
  let W := Layers.term Φ (h-a)
  have nm : Φ ≤ normalizer (L : Set (Perm J)) := norm_term le_normalizer h
  let f := (onParts L).comp (inclusion nm)
  let V' := (W.subgroupOf Φ).map f
  let B' := (B.subgroupOf Φ).map f
  let p := part L y
  have acts (u : Φ) (z : J) : f u (part L z) = part L (u.val z) :=
    apply_part (inclusion nm u) z
  have endV : Layers.term V' a = ⊥ := by
    unfold V'
    rw [← Layers.map,term_subgroup (show W ≤ Φ from Layers.le Φ _),Subgroup.map_eq_bot_iff]
    intro u hu
    have hw : u.val ∈ Layers.term W a := mem_subgroupOf.mp hu
    unfold W at hw
    rw [← Layers.add] at hw
    have hl : u.val ∈ L := Layers.decreasing Φ (show h ≤ h-a+a by omega) hw
    exact MonoidHom.mem_ker.mpr (onParts_trivial (inclusion nm u) hl)
  have endB : Layers.term B' τ = ⊥ := by
    unfold B'
    rw [← Layers.map,term_subgroup sub,Subgroup.map_eq_bot_iff]
    intro u hu
    have he : u.val ∈ Layers.term Φ τ := Layers.mono sub τ (mem_subgroupOf.mp hu)
    rw [done,mem_bot] at he
    rw [show u = 1 from Subtype.ext he]
    exact f.ker.one_mem
  have sol : Group.IsSolvable B' := image_soluble endB
  have norm : B' ≤ normalizer (V' : Set (Perm (parts L))) :=
    image_norm f (norm_term (sub.trans le_normalizer) _)
  have fix : ∀ b ∈ B', b p = p := by
    rintro _ ⟨g,hg,rfl⟩
    unfold p
    rw [acts,fixed _ (mem_subgroupOf.mp hg)]
  have size : (Nat.card (parts L):ℝ) ≤ P :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective
      (f := block L)))).trans dim
  have d : depth P a < i := by unfold depth; omega
  have step := block_step (parts_statement large a) size norm fix endV
  intro u hu
  have inside := sub (Layers.le B i hu)
  let g : Φ := ⟨u,inside⟩
  have hB : f g ∈ Layers.term B' (depth P a) := by
    apply Layers.decreasing B' d.le
    unfold B'
    rw [← Layers.map,term_subgroup sub]
    exact mem_map.mpr ⟨g,mem_subgroupOf.mpr hu,rfl⟩
  refine ⟨inside,fun z hz => ?_⟩
  have part_mem : part L z ∈ block V' p := by
    obtain ⟨v,hv,rfl⟩ := hz
    let w : Φ := ⟨v,Layers.le Φ _ hv⟩
    exact ⟨f w,mem_map.mpr ⟨w,mem_subgroupOf.mpr hv,rfl⟩,acts w y⟩
  exact (acts g z).symm.trans (step _ hB _ part_mem)

end BabaiDiameter.LogLog.Depth.Ball
