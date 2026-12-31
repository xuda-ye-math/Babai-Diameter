import BabaiDiameter.LogLog.PackingPrediction

/-! The maximal dense subset of the low indices and its components. A
component is represented by its first vertex in a fixed enumeration. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

structure Space (I : Type) where
  p : Law I
  ρ : I → I → ℝ
  H : Finset I
  refl : ∀ i, ρ i i = 0
  symm : ∀ i j, ρ i j = ρ j i
  tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l

/-- The second coordinate is the local mass threshold, including division by d. -/
structure Scale where
  r : ℝ
  q : ℝ
  ξ : ℝ

structure Relax (a b : Scale) : Prop where
  radius : a.r ≤ b.r
  threshold : b.q ≤ a.q
  edge : a.ξ ≤ b.ξ

namespace Space
variable {I : Type} [Fintype I] (s : Space I) {a b : Scale} {i j l : I}

def Dense (c : Scale) (D : Finset I) : Prop :=
  ∀ i ∈ D, i ∉ s.H ∧ c.q ≤ s.p.pr (fun j => j ∈ D ∧ s.ρ i j ≤ c.r)

def core (c : Scale) : Finset I :=
  univ.filter (fun i => ∃ D, s.Dense c D ∧ i ∈ D)

theorem maximal {D : Finset I} (h : s.Dense a D) : D ⊆ s.core a :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,D,h,hi⟩

theorem dense (c : Scale) : s.Dense c (s.core c) := by
  intro i hi
  obtain ⟨D,h,u⟩ := (mem_filter.mp hi).2
  exact ⟨(h i u).1, (h i u).2.trans (s.p.pr_mono fun _ t => ⟨s.maximal h t.1,t.2⟩)⟩

theorem core_mono (h : Relax a b) : s.core a ⊆ s.core b := by
  apply s.maximal
  intro i hi
  have e := s.dense a i hi
  exact ⟨e.1, h.threshold.trans (e.2.trans (s.p.pr_mono fun _ t => ⟨t.1,t.2.trans h.radius⟩))⟩

/-- Reachability defined in terms of subsets closed under edges. -/
def Link (c : Scale) (i j : I) : Prop :=
  ∀ f : I → Prop, (∀ x ∈ s.core c, ∀ y ∈ s.core c, s.ρ x y ≤ c.ξ → f x → f y) → f i → f j

theorem loop (c : Scale) (i : I) : s.Link c i i := fun _ _ => id

theorem edge (hi : i ∈ s.core a) (hj : j ∈ s.core a) (e : s.ρ i j ≤ a.ξ) : s.Link a i j :=
  fun _ h => h _ hi _ hj e

theorem flip (h : s.Link a i j) : s.Link a j i := by
  intro f hf fj
  by_contra nf
  exact h (fun x => ¬f x) (fun x hx y hy e nx fy =>
    nx (hf y hy x hx (by rw [s.symm]; exact e) fy)) nf fj

theorem join (h : s.Link a i j) (u : s.Link a j l) : s.Link a i l :=
  fun f hf hi => u f hf (h f hf hi)

theorem inside (h : s.Link a i j) (hi : i ∈ s.core a) : j ∈ s.core a :=
  h (fun x => x ∈ s.core a) (fun _ _ _ hy _ _ => hy) hi

theorem link_mono (u : Relax a b) (h : s.Link a i j) : s.Link b i j :=
  fun f hf => h f (fun x hx y hy e => hf x (s.core_mono u hx) y (s.core_mono u hy) (e.trans u.edge))

private theorem first (c : Scale) (i : I) :
    ∃ j, s.Link c i j ∧ ∀ l, s.Link c i l → Fintype.equivFin I j ≤ Fintype.equivFin I l := by
  let S := univ.filter (s.Link c i)
  obtain ⟨j,hj,least⟩ := S.exists_min_image (Fintype.equivFin I)
    ⟨i,mem_filter.mpr ⟨mem_univ _,s.loop c i⟩⟩
  exact ⟨j,(mem_filter.mp hj).2,fun l h => least l (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def label (c : Scale) (i : I) : I := (s.first c i).choose

theorem label_link (c : Scale) (i : I) : s.Link c i (s.label c i) :=
  (s.first c i).choose_spec.1

theorem least (h : s.Link a i j) : Fintype.equivFin I (s.label a i) ≤ Fintype.equivFin I j :=
  (s.first a i).choose_spec.2 j h

theorem label_eq : s.label a i = s.label a j ↔ s.Link a i j := by
  constructor
  · intro e
    have h := s.label_link a i
    rw [e] at h
    exact s.join h (s.flip (s.label_link a j))
  · intro h
    exact (Fintype.equivFin I).injective (le_antisymm (s.least (s.join h (s.label_link a j)))
      (s.least (s.join (s.flip h) (s.label_link a i))))

theorem fixed (c : Scale) (i : I) : s.label c (s.label c i) = s.label c i :=
  (s.label_eq.mpr (s.label_link c i)).symm

variable [DecidableEq I]

/-- Every point except the first in each component. -/
def later (c : Scale) : Finset I :=
  univ.filter (fun x => s.label c x ≠ x)

theorem later_mono (u : Relax a b) : s.later a ⊆ s.later b := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 ?_⟩
  apply (Fintype.equivFin I).injective
  refine le_antisymm (s.least (s.loop a x)) ?_
  have w := s.least (s.link_mono u (s.label_link a x))
  rw [e] at w
  exact w

def changes (a b : Scale) : Finset I :=
  (s.core b \ s.core a) ∪ (s.later b \ s.later a)

def Stable (a b : Scale) (i : I) : Prop :=
  i ∈ s.core b ∧ ∀ j ∈ s.changes a b, ¬ s.Link b i j

theorem Stable.old {s : Space I} (st : s.Stable a b i) (h : s.Link b i j) :
    j ∈ s.core a := by
  by_contra bad
  exact st.2 j (mem_union.mpr (.inl (mem_sdiff.mpr ⟨s.inside h st.1,bad⟩))) h

theorem Stable.label {s : Space I} (st : s.Stable a b i) (u : Relax a b) (h : s.Link b i j) :
    s.label a j = s.label b i := by
  have l := s.join h (s.link_mono u (s.label_link a j))
  have e : s.label b (s.label a j) = s.label a j := by
    by_contra n
    exact st.2 _ (mem_union.mpr (.inr (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,n⟩,fun h => (mem_filter.mp h).2 (s.fixed a j)⟩))) l
  exact e.symm.trans (s.label_eq.mpr l).symm

theorem Stable.same {s : Space I} (st : s.Stable a b i) (u : Relax a b)
    (h : s.Link b i j) : s.Link a i j :=
  s.label_eq.mp ((st.label u (s.loop b i)).trans (st.label u h).symm)

end Space

end BabaiDiameter.LogLog.Packing.Light
