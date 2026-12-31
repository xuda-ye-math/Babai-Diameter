import BabaiDiameter.LogLog.WeightedDisplacement

/-! Bounds for the full central cover, with and without a displacement gap. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Sections Summands Blocks Detection
open scoped Classical

variable {G ι : Type} [Group G] {T : ι → Type} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  {D : Subgroup G} {S : Set ι} {F : BallSystem G} {r : ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ} {s Y b C : ℝ}
  [Finite G] [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

theorem Weighted.cover_bound (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (red : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (c : Cover F q (block T S) r D) {σ : UnitaryRep D I} (inj : Function.Injective σ) :
    weightSum T S ≤ 10000*C*Fintype.card I ∧
    ∀ b : ℝ, (∀ x : D, x ≠ 1 → b ≤ 4 * (σ x - 1).frobeniusNorm ^ 2) →
      weightSum T S * b ≤ 10000*C*Fintype.card I*log (2*Fintype.card I)^2 := by
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨K,f,d,φ,hφ⟩ := UnitaryRep.exists_isCompleteFamily D
  let J := (j : K) × Fin (UnitaryRep.multiplicity (φ j) σ)
  let τ (j : J) := φ j.1
  obtain ⟨U,h⟩ := hφ.exists_isDecomposition σ
    (a:=fun j => UnitaryRep.multiplicity (φ j) σ) (fun _ => rfl)
  have irr (j : J) : (τ j).IsIrreducible := hφ.isIrreducible j.1
  have choose_one (i : ι) : ∃ x : D, i ∈ S → x ∈ internal q D i ∧ x ≠ 1 := by
    by_cases hi : i ∈ S
    · obtain ⟨x,m,n⟩ := Summands.exists_ne_one c na hi
      exact ⟨x,fun _ => ⟨m,n⟩⟩
    exact ⟨1,fun t => (hi t).elim⟩
  choose x t using choose_one
  let L := (Set.toFinite S).toFinset
  have mem (i) (hi : i ∈ L) := t i ((Set.toFinite S).mem_toFinset.mp hi)
  have wn (i) : 0 ≤ log (Nat.card (T i)) := Layers.card_log _
  have bound (j : J) : ∑ i ∈ L with τ j (x i) ≠ 1, log (Nat.card (T i)) ≤
      100*C*log (2*d j.1)^2 := by
    let A := L.filter fun i => τ j (x i) ≠ 1
    have sub : (A : Set ι) ⊆ S :=
      fun _ hi => (Set.toFinite S).mem_toFinset.mp (Finset.mem_filter.mp hi).1
    have act (i) (hi : i ∈ (A : Set ι)) : ∃ y ∈ internal q D i, τ j y ≠ 1 :=
      ⟨x i,(t i (sub hi)).1,(Finset.mem_filter.mp hi).2⟩
    have u := weighted_active degree ch na red c (irr j) sub act
    have eq : (Set.toFinite (A : Set ι)).toFinset = A := by ext; simp
    rw [weightSum,eq,Fintype.card_fin] at u
    exact u
  refine ⟨Weighted.sum_plain ch h irr inj wn (fun i hi => (mem i hi).2) bound,?_⟩
  intro b lo
  exact Weighted.sum_displacement ch h irr wn bound (fun i hi => lo (x i) (mem i hi).2)

theorem weighted_central (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (red : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (h : Chart F s Y M) (p : Lower F s Y M b) (c : Cover F q (block T S) (s*Y^26) D) :
    weightSum T S * b ≤ 10000*C*Fintype.card I*log (2*Fintype.card I)^2 := by
  obtain ⟨σ,inj,t⟩ := h.faithful D (fun _ m => h.mono (c.short _ m) (by decide))
  apply (Weighted.cover_bound degree ch na red c inj).2
  intro x nx
  exact Summands.lower h p (h.mono (c.short _ x.2) (by decide)) nx (t x)

theorem plain_central (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (red : ∀ i, ¬ IsAlternatingCopy (T i) ∨ Nat.card (T i) ≤ 60)
    (h : Chart F s Y M) (c : Cover F q (block T S) (s*Y^26) D) :
    weightSum T S ≤ 10000*C*Fintype.card I := by
  obtain ⟨σ,inj,_⟩ := h.faithful D (fun _ m => h.mono (c.short _ m) (by decide))
  exact (Weighted.cover_bound degree ch na red c inj).1

end BabaiDiameter.LogLog
