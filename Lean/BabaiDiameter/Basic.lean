import Reduction.Balls

/-! Undirected word length, graph diameter and the logarithmic group order. -/

set_option autoImplicit false
namespace BabaiDiameter
universe u

/-- Every element has a word of length at most R in the given letters and their inverses. -/
def WordBound {G : Type u} [Group G] (S : Set G) (R : ℝ) : Prop :=
  ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ R ∧ w.prod = g

/-- Transfer the finite word ball lemmas to arbitrary generating sets.
Generation matters because Mathlib's natural-valued diameter is zero for disconnected graphs. -/
theorem diam_le_iff_words {G : Type u} [Group G] [Finite G] [Nontrivial G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) {R : ℝ} (hR : 0 ≤ R) :
    ((SimpleGraph.mulCayley S).diam : ℝ) ≤ R ↔ WordBound S R := by
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [Vtlean.FiniteSimple.diam_le_iff hS hR]
  exact forall_congr' fun _ => Vtlean.NonVN.mem_ball_iff hR

/-- The scale uses the natural logarithm and is rounded up before the second logarithm. -/
noncomputable def scale (N : ℕ) : ℕ := ⌈Real.log (N : ℝ)⌉₊

end BabaiDiameter
