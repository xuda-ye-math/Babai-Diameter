import BabaiDiameter.LogLog.PackingBlocksMatch

/-! A common partition of the light indices for all approximately isometric
relations with a good coupling. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Packing
open Light Finset
open scoped Classical

theorem light_blocks {I : Type} [Fintype I] [DecidableEq I] (p : Law I) (ρ : I → I → ℝ)
    (nn : ∀ i j, 0 ≤ ρ i j) (refl : ∀ i, ρ i i = 0) (symm : ∀ i j, ρ i j = ρ j i)
    (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l) {k d M : ℝ} (big : 10^30 ≤ k)
    (size : (Fintype.card I:ℝ) ≤ d) (mb : k^1000 ≤ M) (H : Finset I)
    (low : ∀ i, i ∉ H → p.pr (fun j => ρ i j ≤ 1/k^81) ≤ 8*k^4/d) :
    ∃ (D : Finset I) (b : I → I), (∀ i ∈ D, i ∉ H) ∧
      p.pr (fun i => i ∉ H ∧ i ∉ D) ≤ 2/k^50 ∧
      (∀ j ∈ D.image b, 1/(2*k^50*d) ≤ p.pr (fun i => i ∈ D ∧ b i = j) ∧
        p.pr (fun i => i ∈ D ∧ b i = j) ≤ 8*k^4/d) ∧
      (∀ i ∈ D, ∀ j ∈ D, b i = b j → ρ i j ≤ 1/k^120) ∧
      ∀ (ν : Law (I × I)) (R : I → I → Prop), ν.map Prod.fst = p → ν.map Prod.snd = p →
      (∀ i j a b, R i j → R a b → |ρ i a - ρ j b| ≤ 1/M^1000) →
      ν.pr (fun x => ¬(R x.1 x.2 ∧ (x.1 ∈ H ↔ x.2 ∈ H))) ≤ 1/M^80 →
      ∃ (e : Equiv.Perm I) (E : Finset I), (∀ j ∈ D.image b, e j ∈ D.image b) ∧
        p.pr (fun i => i ∈ D ∧ i ∉ E) ≤ 1/M^3 ∧
        (∀ i ∈ D, i ∈ E → (∃ j ∈ D, R i j ∧ b j = e (b i)) ∧
          (∀ j ∈ D, R i j → b j = e (b i))) ∧
        ν.pr (fun x => x.1 ∈ D ∧ x.2 ∉ D) ≤ 1/M^3 := by
  let s : Space I :=
    ⟨p,ρ,H,fun i => le_antisymm (refl i).le (nn i i),symm,tri⟩
  have h : Bounds s k d M := ⟨big,size,mb,low⟩
  obtain ⟨a,b,c⟩ := h.choose
  let D := s.core b
  refine ⟨D,s.label b,fun i hi => (s.dense b i hi).1,h.discard c.shift.new,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨Bounds.lower c.shift.new hi,h.upper c.shift.new _⟩
  · exact fun i hi j _ eq => h.diameter c.shift.new hi (s.label_eq.mp eq)
  intro ν R left right close loss
  let t : Trial s M :=
    { ν := ν, src := Prod.fst, dst := Prod.snd
      good := fun z => R z.1 z.2 ∧ (z.1 ∈ H ↔ z.2 ∈ H)
      left := left, right := right
      status := fun _ h => h.2
      dist := fun _ _ u v => close _ _ _ _ u.1 v.1
      loss := loss }
  obtain ⟨e,perm,map⟩ := t.matching c
  let E := univ.filter (fun i => ∃ z, t.Kept a b d z ∧ z.1 = i)
  refine ⟨e,E,perm,?_,?_,?_⟩
  · rw [← left, Law.pr_map]
    apply le_trans _ (t.discarded c)
    exact ν.pr_mono fun z hz => ⟨hz.1,fun kept =>
      hz.2 (mem_filter.mpr ⟨mem_univ _,z,kept,rfl⟩)⟩
  · intro i hi ie
    obtain ⟨z,keep,rfl⟩ := (mem_filter.mp ie).2
    have ze : s.label b z.2 = e (s.label b z.1) := (map z keep).symm
    refine ⟨⟨z.2,keep.2.2.1.1,keep.1.1,ze⟩,?_⟩
    intro j hj rel
    have ok : t.good (z.1,j) :=
      ⟨rel,iff_of_false (s.dense b _ hi).1 (s.dense b _ hj).1⟩
    have same := Trial.coherent (z := z) (w := (z.1,j)) c keep.2.1 keep.1 ok
      (s.loop _ _) (s.loop _ _)
    exact (s.label_eq.mpr same).symm.trans ze
  · apply le_trans _ (t.discarded c)
    exact ν.pr_mono fun _ hz => ⟨hz.1,fun kept => hz.2 kept.2.2.1.1⟩

end BabaiDiameter.LogLog.Packing
