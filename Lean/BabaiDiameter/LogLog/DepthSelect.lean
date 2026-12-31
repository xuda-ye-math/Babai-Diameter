import BabaiDiameter.LogLog.DepthSelectValue

/-! Select a large set of rows by maximizing log cardinality minus a
multiple of the maximal weighted entropy. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Finset Selection

theorem select_table {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
    [DecidableEq J] [Nonempty J] (σ : α → Equiv.Perm J)
    (w : J → ℝ) (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (B : Finset α) (ne : B.Nonempty) {μ : ℝ} (mp : 0 < μ) :
    ∃ E : Finset α, E ⊆ B ∧ E.Nonempty ∧
      log (B.card:ℝ) - μ * log (Fintype.card J) ≤ log (E.card:ℝ) ∧
      ∀ C C' : Finset α, C ⊆ E → C' ⊆ E → C.Nonempty → C'.Nonempty →
        μ * (∑ y, if (∃ x ∈ C, ∃ x' ∈ C', σ x y = σ x' y) then 0 else w y) ≤
          (log (E.card:ℝ) - log (C.card:ℝ)) + (log (E.card:ℝ) - log (C'.card:ℝ)) := by
  let sets := B.powerset.filter Finset.Nonempty
  have mem (C : Finset α) : C ∈ sets ↔ C ⊆ B ∧ C.Nonempty := by
    simp only [sets,mem_filter,mem_powerset]
  have self := (mem B).mpr ⟨Subset.refl _,ne⟩
  let merit := fun C : Finset α => log (C.card:ℝ) - μ * value σ w C
  obtain ⟨E,hE,best⟩ := exists_max_image sets merit ⟨B,self⟩
  obtain ⟨sub,en⟩ := (mem E).mp hE
  refine ⟨E,sub,en,?_,?_⟩
  · have left := mul_le_mul_of_nonneg_left (value_le σ w nn mass ne) mp.le
    have right := mul_nonneg mp.le (value_ge σ w nn mass en)
    have cmp := best B self
    unfold merit at cmp
    linarith only [left,right,cmp]
  · intro C D ce de cn dn
    have left := best C ((mem C).mpr ⟨ce.trans sub,cn⟩)
    have right := best D ((mem D).mpr ⟨de.trans sub,dn⟩)
    have gain := mul_le_mul_of_nonneg_left (value_gain σ w nn mass ce de cn dn) mp.le
    unfold merit at left right
    unfold missed at gain
    linarith only [left,right,gain]

end BabaiDiameter.LogLog.Depth
