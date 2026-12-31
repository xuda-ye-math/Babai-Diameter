import BabaiDiameter.LogLog.DepthNormalizerBlocks

/-! The two actions of the stabilizer on the parts and on the part
through its fixed point have shorter transitive normal subgroups. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Normalizer
open Real Subgroup Equiv
variable {J : Type} {V L B : Subgroup (Perm J)} {y : J}

def keep (A : Set J) : Subgroup (Perm J) where
  carrier := {g | ∀ z : J, g z ∈ A ↔ z ∈ A}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro g h a b z
    exact (a (h z)).trans (b z)
  inv_mem' := by
    intro g h z
    exact (h (g⁻¹ z)).symm.trans (by simp)

def restrict (A : Set J) : keep A →* Perm A where
  toFun g := g.val.subtypePerm g.property
  map_one' := by apply Perm.ext; intro z; rfl
  map_mul' _ _ := by apply Perm.ext; intro z; rfl

theorem restrict_one {A : Set J} {u : keep A} (h : restrict A u = 1) :
    ∀ z ∈ A, u.val z = z := fun z hz =>
  congrArg Subtype.val (DFunLike.congr_fun h (⟨z,hz⟩ : A))

variable [Finite J] [Group.IsSolvable B] {P : ℝ} {i j : ℕ}

theorem parts_step (ih : Statement P i) (size : (Nat.card J:ℝ) ≤ P)
    (trans : ∀ z : J, ∃ v ∈ V, v y = z) (norm : B ≤ normalizer (V : Set (Perm J)))
    (fix : ∀ b ∈ B, b y = y) (z : J) :
    Layers.term B (depth P i) ≤ keep (block (Layers.term V i) z) := by
  let L := Layers.term V i
  have nv : V ≤ normalizer (L:Set (Perm J)) := norm_term le_normalizer i
  have nb : B ≤ normalizer (L:Set (Perm J)) := norm_term norm i
  have bound : (Nat.card (parts L):ℝ) ≤ P :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective
      (f := block L)))).trans size
  have cover (A : parts L) :
      ∃ u : normalizer (L:Set (Perm J)), u.val ∈ V ∧ onParts L u (part L y) = A := by
    obtain ⟨w,rfl⟩ := Set.rangeFactorization_surjective (f := block L) A
    obtain ⟨u,hu,rfl⟩ := trans w
    exact ⟨⟨u,nv hu⟩,hu,apply_part _ _⟩
  have fixed (g : normalizer (L:Set (Perm J))) (hg : g.val ∈ B) :
      onParts L g (part L y) = part L y := by rw [apply_part,fix _ hg]
  have e := transfer ih nv nb norm (onParts L) (part L y) cover fixed onParts_trivial bound
  intro g hg
  let u : normalizer (L:Set (Perm J)) := ⟨g,nb (Layers.le B _ hg)⟩
  have m : part L (g z) = part L z := by
    rw [← show onParts L u (part L z) = part L (g z) from apply_part u z,e u hg]
    rfl
  have k : block L (g z) = block L z := congrArg Subtype.val m
  exact preserve_block u.property (show g z ∈ block L z from k ▸ refl L (g z))

theorem block_step (ih : Statement P j) (size : (Nat.card J:ℝ) ≤ P)
    (norm : B ≤ normalizer (L:Set (Perm J))) (fix : ∀ b ∈ B, b y = y)
    (done : Layers.term L j = ⊥) :
    ∀ b ∈ Layers.term B (depth P j), ∀ z ∈ block L y, b z = z := by
  let A := block L y
  let x : A := ⟨y,refl L y⟩
  have v : L ≤ keep A := fun ⦃g⦄ h =>
    preserve_block (le_normalizer h) (show g y ∈ block L y from ⟨g,h,rfl⟩)
  have b : B ≤ keep A := fun ⦃g⦄ h =>
    preserve_block (norm h) (show g y ∈ block L y by rw [fix g h]; exact refl L y)
  have cover (z : A) : ∃ u : keep A, u.val ∈ L ∧ restrict A u x = z := by
    obtain ⟨u,hu,e⟩ := z.property
    exact ⟨⟨u,v hu⟩,hu,Subtype.ext e⟩
  have fixed (g : keep A) (hg : g.val ∈ B) : restrict A g x = x := Subtype.ext (fix _ hg)
  have kill (u : keep A) (hu : u.val ∈ Layers.term L j) : restrict A u = 1 := by
    rw [done,mem_bot] at hu
    rw [show u = 1 from Subtype.ext hu,map_one]
  have bound : (Nat.card A:ℝ) ≤ P :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective (Subtype.val : A → J) Subtype.val_injective)).trans size
  have e := transfer ih v b norm (restrict A) x cover fixed kill bound
  intro g hg
  exact restrict_one (A := A) (e ⟨g,b (Layers.le B _ hg)⟩ hg)

end BabaiDiameter.LogLog.Depth.Normalizer
