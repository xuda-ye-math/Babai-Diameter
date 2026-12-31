import BabaiDiameter.LogLog.PackingBlocksChoice

/-! Transport of an entire qualified block, in either direction of a coupling. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

structure Trial {I : Type} (s : Space I) (M : ℝ) where
  ν : Law (I × I)
  src : I × I → I
  dst : I × I → I
  good : I × I → Prop
  left : ν.map src = s.p
  right : ν.map dst = s.p
  status : ∀ z, good z → (src z ∈ s.H ↔ dst z ∈ s.H)
  dist : ∀ z w, good z → good w → |s.ρ (src z) (src w) - s.ρ (dst z) (dst w)| ≤ 1/M^1000
  loss : ν.pr (fun z => ¬good z) ≤ 1/M^80

namespace Trial
variable {I : Type} [Fintype I] {s : Space I} {k d M : ℝ} {a b : Scale} {i j : I}
variable [DecidableEq I] (t : Trial s M)

def reverse : Trial s M where
  ν := t.ν
  src := t.dst
  dst := t.src
  good := t.good
  left := t.right
  right := t.left
  status z ok := (t.status z ok).symm
  dist z w u v := (abs_sub_comm _ _).trans_le (t.dist z w u v)
  loss := t.loss

def lost (b : Scale) (l : I) : ℝ :=
  t.ν.pr (fun z => s.label b (t.src z) = l ∧ ¬ t.good z)

def Qualified (a b : Scale) (d : ℝ) (i : I) : Prop :=
  s.Stable a b i ∧ t.lost b (s.label b i) ≤ slack d M

private def Near (a : Scale) (i x : I) (z : I × I) : Prop :=
  t.good z ∧ s.Link a i (t.src z) ∧ s.ρ x (t.src z) ≤ a.r

variable {t}

private theorem available (c : Cut s k d M a b) (q : t.Qualified a b d i) {x : I}
    (xl : s.Link a i x) : b.q ≤ t.ν.pr (t.Near a i x) := by
  have hi := q.1.old (s.loop b i)
  have hx := s.inside xl hi
  refine le_of_add_le_add_right (c.shift.gap.trans ((s.dense a x hx).2.trans ?_))
  rw [← t.left, Law.pr_map]
  refine le_trans ?_ (add_le_add le_rfl q.2)
  apply t.ν.pr_le_add
  intro z hz
  have l := s.join xl (s.edge hx hz.1 (hz.2.trans c.shift.old.edge))
  by_cases ok : t.good z
  · exact Or.inl ⟨ok,l,hz.2⟩
  · exact Or.inr ⟨(s.label_eq.mpr (s.link_mono c.shift.toRelax l)).symm,ok⟩

/-- The targets of all good pairs from the old component are themselves
dense at the relaxed scale. This includes pairs of zero coupling mass. -/
private theorem destination (c : Cut s k d M a b) (q : t.Qualified a b d i)
    {z : I × I} (ok : t.good z) (l : s.Link a i (t.src z)) : t.dst z ∈ s.core b := by
  let D := univ.filter (fun y => ∃ w, t.good w ∧ s.Link a i (t.src w) ∧ t.dst w = y)
  have zd : t.dst z ∈ D := mem_filter.mpr ⟨mem_univ _,z,ok,l,rfl⟩
  refine s.maximal (D := D) ?_ zd
  intro y hy
  obtain ⟨w,gw,lw,rfl⟩ := (mem_filter.mp hy).2
  have prior := s.inside lw (q.1.old (s.loop b i))
  refine ⟨fun hg => (s.dense a _ prior).1 ((t.status w gw).mpr hg),?_⟩
  rw [← t.right, Law.pr_map]
  apply (available c q lw).trans
  apply t.ν.pr_mono
  intro u hu
  refine ⟨mem_filter.mpr ⟨mem_univ _,u,hu.1,hu.2.1,rfl⟩,?_⟩
  have e := (abs_le.mp (t.dist w u gw hu.1)).1
  linarith only [e,hu.2.2,c.shift.grow]

private theorem nearby (c : Cut s k d M a b) (q : t.Qualified a b d i)
    {x y : I} (e : s.ρ x y ≤ a.ξ) {z w : I × I}
    (u : t.Near a i x z) (v : t.Near a i y w) : s.Link b (t.dst z) (t.dst w) := by
  apply s.edge (destination c q u.1 u.2.1) (destination c q v.1 v.2.1)
  have k₁ := s.tri (t.src z) x (t.src w)
  rw [s.symm (t.src z) x] at k₁
  have k₂ := s.tri x y (t.src w)
  have err := (abs_le.mp (t.dist z w u.1 v.1)).1
  linarith only [err,k₁,k₂,u.2.2,v.2.2,e,c.shift.widen]

theorem landing (c : Cut s k d M a b) (q : t.Qualified a b d i)
    {z : I × I} (ok : t.good z) (l : s.Link b i (t.src z)) : t.dst z ∈ s.core b :=
  destination c q ok (q.1.same c.shift.toRelax l)

/-- Replace intermediate vertices without good pairs by nearby vertices
that do have one. Arbitrary images travel to the same relaxed component. -/
theorem coherent (c : Cut s k d M a b) (q : t.Qualified a b d i)
    {z w : I × I} (uz : t.good z) (uw : t.good w)
    (lz : s.Link b i (t.src z)) (lw : s.Link b i (t.src w)) :
    s.Link b (t.dst z) (t.dst w) := by
  have xz := q.1.same c.shift.toRelax lz
  have xw := q.1.same c.shift.toRelax lw
  let mark := fun x => s.Link a i x ∧ ∀ u, t.Near a i x u → s.Link b (t.dst z) (t.dst u)
  have close (x : I) : s.ρ x x ≤ a.r := (s.refl _).le.trans c.shift.old.rn
  have n₁ : t.Near a i (t.src z) z := ⟨uz,xz,close _⟩
  have base : mark (t.src z) :=
    ⟨xz,fun _ v => nearby c q ((close _).trans c.shift.old.edge) n₁ v⟩
  have step : ∀ x ∈ s.core a, ∀ y ∈ s.core a, s.ρ x y ≤ a.ξ → mark x → mark y := by
    intro x hx y hy e h
    refine ⟨s.join h.1 (s.edge hx hy e),?_⟩
    obtain ⟨u,hu⟩ := t.ν.exists_of_pr_pos
      ((c.bounds.qpos c.shift.new).trans_le (available c q h.1))
    exact fun _ v => s.join (h.2 u hu) (nearby c q e hu v)
  have tail : mark (t.src w) := s.join (s.flip xz) xw mark step base
  exact tail.2 _ ⟨uw,xw,close _⟩

private theorem rejected (t : Trial s M) (c : Cut s k d M a b) :
    (↑(univ.filter (fun l => slack d M < t.lost b l)).card : ℝ) ≤ d/M^5 := by
  let bad := univ.filter (fun l => slack d M < t.lost b l)
  apply le_of_mul_le_mul_right _ c.bounds.slack_pos
  refine le_trans ?_ c.bounds.count
  refine le_trans ?_ t.loss
  calc
    (bad.card:ℝ)*slack d M = ∑ _ ∈ bad, slack d M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ l ∈ bad, t.lost b l := sum_le_sum (fun _ hl => (mem_filter.mp hl).2.le)
    _ ≤ ∑ l, t.lost b l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => t.ν.pr_nonneg _)
    _ = _ := (t.ν.pr_eq_sum_fiber _ (fun z => s.label b (t.src z))).symm

theorem missed (t : Trial s M) (c : Cut s k d M a b) :
    s.p.pr (fun i => i ∈ s.core b ∧ ¬ t.Qualified a b d i) ≤ 1/M^4 := by
  let bad := (s.changes a b).image (s.label b) ∪ univ.filter (fun l => slack d M < t.lost b l)
  have size : (bad.card:ℝ) ≤ 2*d/M^5+d/M^5 := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr card_image_le).trans c.count) (t.rejected c)
  have dp := c.bounds.dpos
  refine le_trans ?_ c.bounds.cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right size (by positivity))
  refine le_trans ?_ (s.p.pr_exists_mem_le_card_mul bad
    (E := fun l i => i ∈ s.core b ∧ s.label b i = l)
    (fun l _ => c.bounds.upper c.shift.new l))
  apply s.p.pr_mono
  intro i hi
  refine ⟨s.label b i,?_,hi.1,rfl⟩
  by_contra none
  apply hi.2
  refine ⟨⟨hi.1,?_⟩,?_⟩
  · intro j hj h
    exact none (mem_union.mpr (.inl (mem_image.mpr ⟨j,hj,(s.label_eq.mpr h).symm⟩)))
  · by_contra! too
    exact none (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,too⟩)))

end Trial

end BabaiDiameter.LogLog.Packing.Light
