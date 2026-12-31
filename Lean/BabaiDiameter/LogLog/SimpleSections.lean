import BabaiDiameter.LogLog.Small

/-! A test for the small-factor class using arbitrary simple sections. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Real
variable {G Q : Type*} [Group G] [Group Q] {B : ℝ}

theorem simple_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ K : Subgroup G, ∃ _ : K.Normal, IsSimpleGroup (G ⧸ K) := by
  let C := {K : Subgroup G | K.Normal ∧ K ≠ ⊤}
  obtain ⟨K,⟨n,ne⟩,mx⟩ := (Set.toFinite C).exists_maximal
    (show C.Nonempty from ⟨⊥,inferInstance,bot_ne_top⟩)
  let q := QuotientGroup.mk' K
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  let _ : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr ne
  refine ⟨K,n,⟨?_⟩⟩
  intro L nl
  by_cases l : L = ⊤
  · exact .inr l
  left
  have hl : L.comap q ≠ ⊤ := fun h => l (comap_injective surj
    (h.trans (Subgroup.comap_top q).symm))
  have sub : K ≤ L.comap q := ker.ge.trans (ker_le_comap q L)
  apply comap_injective surj
  change L.comap q = q.ker
  exact (le_antisymm (mx ⟨nl.comap q,hl⟩ sub) sub).trans ker.symm

theorem Deep.simple_quotient [Finite G] (deep : Deep B (⊤ : Subgroup G)) [Nontrivial G] :
    ∃ K : Subgroup G, ∃ _ : K.Normal, IsSimpleGroup (G ⧸ K) ∧
      ¬ IsMulCommutative (G ⧸ K) ∧ B < log (Nat.card (G ⧸ K) : ℝ) := by
  obtain ⟨K,n,si⟩ := LogLog.simple_quotient G
  have d := deep.map (QuotientGroup.mk' K)
  rw [map_top_of_surjective _ (QuotientGroup.mk'_surjective K)] at d
  have bound := d.greater top_ne_bot
  rw [Nat.card_congr (Subgroup.topEquiv (G:=G ⧸ K)).toEquiv] at bound
  refine ⟨K,n,si,?_,bound⟩
  intro comm
  have h := (commutator_eq_bot_iff _).mpr comm
  rw [_root_.commutator_def,d.perfect] at h
  exact top_ne_bot h

end BabaiDiameter.LogLog
