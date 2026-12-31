import BabaiDiameter.LogLog.PackingBlocksTransfer

/-! Qualified pairs give a partial bijection. Complete it by swaps within the label set. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

variable {I : Type} [DecidableEq I]

private theorem extend {Ω : Type} (u v : Ω → I) (B : Finset I) (S : Finset Ω)
    (hin : ∀ z ∈ S, u z ∈ B ∧ v z ∈ B)
    (match_ : ∀ z ∈ S, ∀ w ∈ S, u z = u w ↔ v z = v w) :
    ∃ e : Equiv.Perm I, (∀ i ∈ B, e i ∈ B) ∧ ∀ z ∈ S, e (u z) = v z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,fun _ h => h,fun _ h => False.elim (notMem_empty _ h)⟩
  | @insert z S _ ih =>
    have inc : S ⊆ insert z S := subset_insert _ _
    obtain ⟨e,stay,old⟩ := ih (fun i hi => hin i (inc hi))
      (fun i hi j hj => match_ i (inc hi) j (inc hj))
    have hz := mem_insert_self z S
    have bz := hin z hz
    refine ⟨e.trans (Equiv.swap (e (u z)) (v z)),?_,?_⟩
    · intro i hi
      rw [Equiv.trans_apply,Equiv.swap_apply_def]
      split_ifs
      · exact bz.2
      · exact stay _ bz.1
      · exact stay _ hi
    · intro w hw
      rw [Equiv.trans_apply]
      by_cases eq : u w = u z
      · rw [eq,Equiv.swap_apply_left,(match_ w hw z hz).mp eq]
      · have h : w ∈ S := (mem_insert.mp hw).resolve_left (fun h => eq (congrArg u h))
        have nv : v w ≠ v z := mt (match_ w hw z hz).mpr eq
        have e₁ : e (u w) ≠ e (u z) := fun w' => eq (e.injective w')
        have e₂ : e (u w) ≠ v z := by rw [old w h]; exact nv
        rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂,old w h]

namespace Trial
variable [Fintype I] {s : Space I} {k d M : ℝ} {a b : Scale}
variable (t : Trial s M)

def Kept (a b : Scale) (d : ℝ) (z : I × I) : Prop :=
  t.good z ∧ t.Qualified a b d (t.src z) ∧ t.reverse.Qualified a b d (t.dst z)

theorem discarded (c : Cut s k d M a b) :
    t.ν.pr (fun z => t.src z ∈ s.core b ∧ ¬t.Kept a b d z) ≤ 1/M^3 := by
  let U := fun x => x ∈ s.core b ∧ ¬t.Qualified a b d x
  let V := fun x => x ∈ s.core b ∧ ¬t.reverse.Qualified a b d x
  have s₁ : t.ν.pr (fun z => U (t.src z)) ≤ 1/M^4 := by
    rw [← Law.pr_map t.ν t.src U,t.left]
    exact t.missed c
  have s₂ : t.ν.pr (fun z => V (t.dst z)) ≤ 1/M^4 := by
    rw [← Law.pr_map t.ν t.dst V,t.right]
    exact t.reverse.missed c
  apply le_trans _ c.bounds.total
  refine le_trans ?_ (add_le_add t.loss ((t.ν.pr_or_le _ _).trans (add_le_add s₁ s₂)))
  apply t.ν.pr_le_add
  intro z hz
  by_cases g : t.good z
  · right
    by_cases q : t.Qualified a b d (t.src z)
    · exact Or.inr ⟨landing c q g (s.loop _ _),fun v => hz.2 ⟨g,q,v⟩⟩
    · exact Or.inl ⟨hz.1,q⟩
  · exact Or.inl g

theorem matching (c : Cut s k d M a b) :
    ∃ e : Equiv.Perm I, (∀ i ∈ (s.core b).image (s.label b), e i ∈ (s.core b).image (s.label b)) ∧
      ∀ z, t.Kept a b d z → e (s.label b (t.src z)) = s.label b (t.dst z) := by
  let S := univ.filter (t.Kept a b d)
  have inside (z : I × I) (hz : z ∈ S) :
      s.label b (t.src z) ∈ (s.core b).image (s.label b) ∧
      s.label b (t.dst z) ∈ (s.core b).image (s.label b) := by
    have h := (mem_filter.mp hz).2
    exact ⟨mem_image_of_mem _ h.2.1.1.1,mem_image_of_mem _ h.2.2.1.1⟩
  have iff (z : I × I) (hz : z ∈ S) (w : I × I) (hw : w ∈ S) :
      s.label b (t.src z) = s.label b (t.src w) ↔ s.label b (t.dst z) = s.label b (t.dst w) := by
    have u := (mem_filter.mp hz).2
    have v := (mem_filter.mp hw).2
    rw [s.label_eq,s.label_eq]
    exact ⟨fun l => coherent c u.2.1 u.1 v.1 (s.loop _ _) l,
      fun l => coherent (t := t.reverse) (z := z) (w := w) c u.2.2 u.1 v.1 (s.loop _ _) l⟩
  obtain ⟨e,perm,map⟩ := extend (fun z => s.label b (t.src z))
    (fun z => s.label b (t.dst z)) _ S inside iff
  exact ⟨e,perm,fun z hz => map z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

end Trial

end BabaiDiameter.LogLog.Packing.Light
