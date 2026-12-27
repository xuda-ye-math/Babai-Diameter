import Reduction.Balls

/-! Undirected word length and the uniform statement of Theorem 1. -/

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

/-- Theorem 1 in the form exp(C (log X)^2), with C independent of G and S. -/
def QuasipolynomialDiameter : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤
        Real.exp (C * Real.log (scale (Nat.card G) : ℝ) ^ 2)

/-- The same uniform assertion in terms of words, with no symmetry assumption on S. -/
theorem quasipolynomial_iff_words : QuasipolynomialDiameter.{u} ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
        WordBound S (Real.exp (C * Real.log (scale (Nat.card G) : ℝ) ^ 2)) := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun G _ _ _ hn S hs =>
      (diam_le_iff_words hs (Real.exp_nonneg _)).mp (h G hn S hs)⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun G _ _ _ hn S hs =>
      (diam_le_iff_words hs (Real.exp_nonneg _)).mpr (h G hn S hs)⟩

end BabaiDiameter
