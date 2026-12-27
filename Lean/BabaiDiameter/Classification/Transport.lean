import BabaiDiameter.Basic

set_option autoImplicit false

/-! Transport to arbitrary copies of the alternating group.
The two estimates on its degree are used separately in Lemma 7.2. -/

namespace BabaiDiameter
open Real
universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem WordBound.pullback {S : Set G} {R : ℝ} (e : G ≃* H)
    (bound : WordBound (e '' S) R) : WordBound S R := by
  intro g
  obtain ⟨w, letters, len, prod⟩ := bound (e g)
  refine ⟨w.map e.symm, ?_, by simpa only [List.length_map] using len, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rcases letters a ha with ⟨s, hs, rfl⟩ | ⟨s, hs, he⟩
    · left
      simpa only [MulEquiv.symm_apply_apply] using hs
    · right
      rw [← map_inv, ← he, MulEquiv.symm_apply_apply]
      exact hs
  · rw [← map_list_prod, prod, MulEquiv.symm_apply_apply]

theorem map_generates (e : G ≃* H) {S : Set G} (gen : Subgroup.closure S = ⊤) :
    Subgroup.closure (e '' S) = ⊤ := by
  change Subgroup.closure (e.toMonoidHom '' S) = ⊤
  rw [← MonoidHom.map_closure, gen, Subgroup.map_top_of_surjective _ e.surjective]

/-- Transport undirected word witnesses in both directions. -/
theorem wordBound_image_iff (e : G ≃* H) {S : Set G} {R : ℝ} :
    WordBound (e '' S) R ↔ WordBound S R := by
  refine ⟨WordBound.pullback e, fun h => WordBound.pullback e.symm ?_⟩
  simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using h

theorem diam_image [Finite G] [Nontrivial G] [Finite H] [Nontrivial H]
    (e : G ≃* H) {S : Set G} (gen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley (e '' S)).diam = (SimpleGraph.mulCayley S).diam := by
  have bound (n : ℕ) :
      (SimpleGraph.mulCayley (e '' S)).diam ≤ n ↔ (SimpleGraph.mulCayley S).diam ≤ n := by
    have nonneg := Nat.cast_nonneg (α := ℝ) n
    rw [← Nat.cast_le (α := ℝ), diam_le_iff_words (map_generates e gen) nonneg,
      wordBound_image_iff e, ← diam_le_iff_words gen nonneg, Nat.cast_le]
  exact le_antisymm ((bound _).mpr le_rfl) ((bound _).mp le_rfl)

end BabaiDiameter
