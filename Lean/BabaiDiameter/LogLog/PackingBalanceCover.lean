import BabaiDiameter.LogLog.PackingBalanceThreshold

/-! Bounded-diameter classes from a maximal family of separated high points. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} [DecidableEq I] {ρ : I → I → ℝ} {r c : ℝ}

private theorem separated (H : Finset I) (rp : 0 ≤ r)
    (refl : ∀ i, ρ i i = 0) (symm : ∀ i j, ρ i j = ρ j i) :
    ∃ C : Finset I, C ⊆ H ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → 2*r < ρ i j) ∧
      ∀ i ∈ H, ∃ j ∈ C, ρ i j ≤ 2*r := by
  let ok (A : Finset I) := ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*r < ρ i j
  let S := H.powerset.filter ok
  have ne : S.Nonempty := ⟨∅,by simp [S,ok]⟩
  obtain ⟨C,hC,maximal⟩ := S.exists_max_image card ne
  obtain ⟨sub,sep⟩ := mem_filter.mp hC
  have sub' := mem_powerset.mp sub
  refine ⟨C,sub',sep,?_⟩
  intro i hi
  by_contra! far
  have ni : i ∉ C := by
    intro h
    have e := far i h
    rw [refl] at e
    linarith
  have good : ok (insert i C) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hxC <;> rcases mem_insert.mp hy with rfl|hyC
    · exact False.elim (ne rfl)
    · exact far _ hyC
    · rw [symm]; exact far _ hxC
    · exact sep _ hxC _ hyC ne
  have le := maximal (insert i C)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub'),good⟩)
  rw [card_insert_of_notMem ni] at le
  omega

theorem cover (p : Law I) (H : Finset I) (rp : 0 ≤ r)
    (refl : ∀ i, ρ i i = 0) (symm : ∀ i j, ρ i j = ρ j i)
    (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l) (cp : 0 < c)
    (high : ∀ i ∈ H, c/4 ≤ p.pr (fun j => ρ i j ≤ r)) :
    ∃ a : I → I, ((H.image a).card:ℝ) ≤ 4/c ∧
      ∀ i ∈ H, ∀ j ∈ H, a i = a j → ρ i j ≤ 4*r := by
  obtain ⟨C,sub,sep,cov⟩ := separated H rp refl symm
  have total : ∑ i ∈ C, p.pr (fun j => ρ i j ≤ r) ≤ 1 := by
    refine disjoint_sum p C (fun i j => ρ i j ≤ r) ?_
    intro x hx y hy z xz yz
    by_contra n
    have h := tri x z y
    rw [symm z y] at h
    linarith only [h,xz,yz,sep x hx y hy n]
  have size : (C.card:ℝ) ≤ 4/c := by
    have e := (sum_le_sum (s := C) (fun i h => high i (sub h))).trans total
    rw [sum_const,nsmul_eq_mul] at e
    rw [le_div_iff₀ cp]
    linarith only [e]
  have choose (i : I) : ∃ j, i ∈ H → j ∈ C ∧ ρ i j ≤ 2*r := by
    by_cases h : i ∈ H
    · obtain ⟨j,hj,e⟩ := cov i h
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    · exact ⟨i,fun hi => (h hi).elim⟩
  choose a ha using choose
  have sub' : H.image a ⊆ C := image_subset_iff.mpr fun i hi => (ha i hi).1
  refine ⟨a,le_trans (Nat.cast_le.mpr (card_le_card sub')) size,?_⟩
  intro i hi j hj eq
  have e := tri i (a i) j
  rw [symm (a i) j,eq] at e
  have h := (ha i hi).2
  rw [eq] at h
  linarith only [e,h,(ha j hj).2]

end BabaiDiameter.LogLog.Packing.Balance
