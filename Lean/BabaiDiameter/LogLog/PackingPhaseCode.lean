import BabaiDiameter.LogLog.PackingPhaseRows

/-! Encode a finite list of rows by maximal separated nets in their individual row spaces. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

variable {G A B : Type} {Y : Finset G} {p : G → A → B → ℂ} {k : ℝ} {R : Finset A}

def RowLimit (Y : Finset G) (v : G → B → ℂ) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ Z ⊆ Y, (∀ y ∈ Z, ∀ t ∈ Z, y ≠ t → ∃ j, δ ≤ ‖v y j-v t j‖) → Z.card ≤ N

private theorem representatives {δ : ℝ} {N : ℕ} {v : G → B → ℂ}
    (ne : Y.Nonempty) (gp : 0 < δ) (count : RowLimit Y v δ N) :
    ∃ Z : Finset G, Z.card ≤ N ∧ ∃ c : G → Z, ∀ y ∈ Y, ∀ j, ‖v y j-v (c y) j‖ < δ := by
  let far (Z : Finset G) := ∀ y ∈ Z, ∀ t ∈ Z, y ≠ t → ∃ j, δ ≤ ‖v y j-v t j‖
  have empty : far ∅ := fun y h => False.elim (notMem_empty y h)
  obtain ⟨Z,hz,best⟩ := (Y.powerset.filter far).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  obtain ⟨sub,apart⟩ := mem_filter.mp hz
  have zy := mem_powerset.mp sub
  have cover (y : G) (hy : y ∈ Y) : ∃ t ∈ Z, ∀ j, ‖v y j-v t j‖ < δ := by
    by_cases yz : y ∈ Z
    · exact ⟨y,yz,fun j => by rwa [sub_self,norm_zero]⟩
    by_contra! bad
    apply (card_lt_card (ssubset_insert yz)).not_ge
    refine best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hy,zy⟩),?_⟩)
    intro u hu t ht h
    rcases mem_insert.mp hu with rfl|uZ
    · exact bad t ((mem_insert.mp ht).resolve_left (Ne.symm h))
    rcases mem_insert.mp ht with rfl|tZ
    · obtain ⟨j,hj⟩ := bad u uZ
      exact ⟨j,by rw [norm_sub_rev]; exact hj⟩
    exact apart u uZ t tZ h
  obtain ⟨a,ha⟩ := ne
  have pick (y : G) : ∃ z : Z, y ∈ Y → ∀ j, ‖v y j-v z j‖ < δ := by
    by_cases h : y ∈ Y
    · obtain ⟨t,ht,e⟩ := cover y h
      exact ⟨⟨t,ht⟩,fun _ => e⟩
    · obtain ⟨t,ht,_⟩ := cover a ha
      exact ⟨⟨t,ht⟩,fun hy => False.elim (h hy)⟩
  choose c good using pick
  exact ⟨Z,count _ zy apart,c,good⟩

theorem encode (p : G → A → B → ℂ) (ne : Y.Nonempty) (gp : 0 < gap k)
    (R : Finset A) (N : ℕ) (limit : ∀ i ∈ R, RowLimit Y (fun y => p y i) (gap k) N) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      log ((Y.image c).card:ℝ) ≤ R.card*log N ∧
      ∀ y ∈ Y, ∀ t ∈ Y, c y = c t → ∀ i ∈ R, ∀ j, ‖p y i j-p t i j‖ ≤ 2*gap k := by
  choose Z small repr near using fun i : R => representatives ne gp (limit _ i.property)
  let C := ∀ i : R, Z i
  let : DecidableEq C := fun a b => Classical.propDecidable (a = b)
  let c : G → C := fun y i => repr i y
  refine ⟨C,inferInstance,c,?_,?_⟩
  · have bound : (Y.image c).card ≤ N^R.card := by
      refine (card_le_univ _).trans ?_
      unfold C
      rw [Fintype.card_pi]
      simpa only [card_univ,Fintype.card_coe] using
        prod_le_pow_card univ (fun i : R => (Z i).card) N (fun i _ => small i)
    have pre := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (ne.image c)) : 0 < (↑(Y.image c).card:ℝ))
      (Nat.cast_le.mpr bound)
    rwa [Nat.cast_pow,log_pow] at pre
  · intro y hy t ht e i hi j
    let w : R := ⟨i,hi⟩
    have h := near w y hy j
    have f : repr w y = repr w t := congrFun e w
    rw [f] at h
    apply (norm_sub_le_norm_sub_add_norm_sub _ (p (repr w t) i j) _).trans
    rw [two_mul,norm_sub_rev _ (p t i j)]
    exact add_le_add h.le (near w t ht j).le

end BabaiDiameter.LogLog.Packing.PhaseRows
