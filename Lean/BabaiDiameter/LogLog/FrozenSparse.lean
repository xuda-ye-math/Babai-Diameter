import BabaiDiameter.LogLog.FrozenMarked

/-! Take a small collection from the actual defining words, with no
symmetrization cost. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real

variable {L : Type} [Group L] [Finite L] {Z : ℕ}

theorem internal_generators (T : Set L) :
    ∃ A : Finset (Subgroup.closure T), Subgroup.closure (A : Set (Subgroup.closure T)) = ⊤ ∧
      ∀ x ∈ A, x.val ∈ T := by
  obtain ⟨A,eq⟩ := ((Subgroup.closure T).subtype ⁻¹' T).toFinite.exists_finset_coe
  refine ⟨A,by rw [eq,Subgroup.closure_preimage_eq_top],?_⟩
  intro x hx
  exact (show x ∈ (Subgroup.closure T).subtype ⁻¹' T by rw [← eq]; exact hx)

theorem subgroup_size (size : log (Nat.card L) ≤ 2*(Z:ℝ)) (K : Subgroup L) :
    log (Nat.card K) ≤ 2*(Z:ℝ) :=
  (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Subgroup.card_le_card_group K))).trans size

theorem few_generators (size : log (Nat.card L) ≤ 2*(Z:ℝ)) (T : Set L) :
    ∃ (n : ℕ) (y : Fin n → Subgroup.closure T), n ≤ 4*Z ∧
      (∀ a, (y a).val ∈ T) ∧ Subgroup.closure (Set.range y) = ⊤ := by
  classical
  obtain ⟨A,gen,mem⟩ := internal_generators T
  obtain ⟨B,sub,count,cover⟩ := sparse_cover (subgroup_size size (Subgroup.closure T)) A
  have e := closure_of_cover (by positivity) cover gen
  let y : Fin B.card → Subgroup.closure T := fun i => (B.equivFin.symm i).val
  refine ⟨B.card,y,?_,fun i => mem _ (sub (B.equivFin.symm i).property),?_⟩
  · rw [show 2*(2*(Z:ℝ)) = 4*Z by ring] at count
    exact_mod_cast count
  · have eq : Set.range y = (B : Set (Subgroup.closure T)) := by
      ext t
      constructor
      · rintro ⟨i,rfl⟩
        exact (B.equivFin.symm i).property
      · intro ht
        exact ⟨B.equivFin ⟨t,ht⟩,by simp [y]⟩
    rwa [eq]

variable {F I : Type} [Group F] [Finite F] [Fintype I]
    {S : Finset (F × Equiv.Perm I)} {j r : ℕ} {P : Finset I}

theorem paired_sparse (size : log (Nat.card (F × Equiv.Perm I)) ≤ 2*(Z:ℝ)) (le : r ≤ Z^16) :
    ∃ (n : ℕ) (y : Fin n → paired S j P r), n ≤ 4*Z ∧
      (∀ a, (y a).val ∈ ball S ((Z:ℝ)^16)) ∧ Subgroup.closure (Set.range y) = ⊤ := by
  obtain ⟨n,y,count,short,gen⟩ := few_generators size (letters S j P r)
  exact ⟨n,y,count,fun i => ball_mono (by exact_mod_cast le : (r:ℝ) ≤ (Z:ℝ)^16)
    (short i).1,gen⟩

end BabaiDiameter.LogLog.Frozen
