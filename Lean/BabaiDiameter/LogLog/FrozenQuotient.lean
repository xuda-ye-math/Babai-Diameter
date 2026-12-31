import BabaiDiameter.LogLog.FrozenPoint

/-! Quotients by point stabilizers encode the simultaneous motion of two points. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen

theorem quotient_actions {L I : Type} [Group L] [Finite L] [Fintype I]
    (p : L →* Equiv.Perm I) {H : Subgroup L} (ab : IsMulCommutative H)
    {Y : Type} (β : FreeGroup Y →* H) (onto : Function.Surjective β) :
    ∃ (B : I → Type) (_ : ∀ i, CommGroup (B i)) (_ : ∀ i, Finite (B i))
      (b : ∀ i, FreeGroup Y →* B i), (∀ i, Function.Surjective (b i)) ∧
      (∀ i, Nat.card (B i) ≤ Fintype.card I) ∧
      (∀ i u, b i u = 1 ↔ p (β u).val i = i) ∧
      ∀ i j, Bad p H i j ↔ ¬Function.Surjective (fun u => (b i u,b j u)) := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := isMulCommutative_iff.mp ab }
  let B (i : I) := H ⧸ pointStab p H i
  let q (i : I) : H →* B i := QuotientGroup.mk' (pointStab p H i)
  let b (i : I) := (q i).comp β
  have ontoQ (i : I) : Function.Surjective (q i) := QuotientGroup.mk'_surjective _
  have eq (i : I) (u : FreeGroup Y) (g : H) : b i u = q i g ↔ p (β u).val i = p g.val i := by
    change (↑(β u) : H ⧸ pointStab p H i) = ↑g ↔ _
    rw [QuotientGroup.eq,point_stab_eq]
  refine ⟨B,fun i => inferInstance,fun i => inferInstance,b,
    fun i => (ontoQ i).comp onto,?_,?_,?_⟩
  · intro i
    change Nat.card (H ⧸ pointStab p H i) ≤ _
    rw [← Subgroup.index_eq_card,point_index]
    exact points_limit p H i
  · intro i u
    rw [← map_one (q i),eq]
    simp
  · intro i j
    unfold Bad
    apply not_congr
    constructor
    · rintro all ⟨x,y⟩
      obtain ⟨g,rfl⟩ := ontoQ i x
      obtain ⟨h,rfl⟩ := ontoQ j y
      obtain ⟨k,hk,e,f⟩ := all g g.property h h.property
      obtain ⟨u,hu⟩ := onto ⟨k,hk⟩
      exact ⟨u,Prod.ext ((eq i u g).mpr (by rw [hu]; exact e))
        ((eq j u h).mpr (by rw [hu]; exact f))⟩
    · intro both g hg h hh
      obtain ⟨u,hu⟩ := both (q i ⟨g,hg⟩,q j ⟨h,hh⟩)
      exact ⟨β u,(β u).property,(eq i u ⟨g,hg⟩).mp (congrArg Prod.fst hu),
        (eq j u ⟨h,hh⟩).mp (congrArg Prod.snd hu)⟩

end BabaiDiameter.LogLog.Frozen
