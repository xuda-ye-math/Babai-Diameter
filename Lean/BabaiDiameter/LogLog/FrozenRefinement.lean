import BabaiDiameter.LogLog.FrozenRefineFixed

/-! A single refinement of the conjugation record. The logarithm of the
number of new labels is at most 64 times the square of the logarithm of
the dimension bound. The marked derived term fixes a short nonzero element. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen

theorem refinement {G I C : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I] [Nonempty I]
    (V : BallSystem G) (l : G → ℝ) (zero : l 1 = 0)
    (mem : ∀ g r, 0 ≤ r → (g ∈ V.sets r ↔ l g ≤ r)) (nn : ∀ g, 0 ≤ l g)
    (Z R : ℕ) (large : 10^10 ≤ Z) (lo : 100 ≤ R) (slow : R^4000 ≤ Z)
    (size : Real.log (Nat.card G) ≤ (Z:ℝ))
    (A : G → Matrix I I ℂ) (chart : Blocks.Chart V ((Z:ℝ)^300) Z A) (dim : Fintype.card I ≤ R)
    (gap : ∀ g ∈ V.sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ (A g-1).frobeniusNorm^2)
    (T : Finset G) (small : ∀ x ∈ T, x ∈ V.sets 1) (c : G → C)
    (H : Subgroup G) (eq : H = Subgroup.closure (diff T c))
    (B : Subgroup G) [IsMulCommutative B] [Nontrivial B]
    (norm : H ≤ Subgroup.normalizer (B : Set G)) (j : ℕ) (depth : (4:ℝ)^j ≤ (Z:ℝ)^10)
    (trivial : Layers.term H (j+1) ≤ Subgroup.centralizer (B : Set G))
    (P : Set (Additive B →+ AddCircle (1:ℝ)))
    (test : ∀ y : Additive B, (∀ χ ∈ P, ‖χ y‖ < 1/8) → l y.toMul.val ≤ (Z:ℝ)^276)
    (caseSplit : P = ∅ ∨ ((∀ y, (∀ χ ∈ P, χ y = 0) → y = 0) ∧
      ∃ X₀ : Set (Additive B), AddSubgroup.closure X₀ = ⊤ ∧
        (∀ x ∈ X₀, l x.toMul.val ≤ (Z:ℝ)^277) ∧
        ∀ x ∈ X₀, ∀ χ ∈ P, ∀ h ∈ H, l h ≤ 2*(Z:ℝ)^96 →
          ∀ y : Additive B, y.toMul.val = h⁻¹*x.toMul.val*h → ‖χ y‖ ≤ (Z:ℝ)⁻¹^40)) :
    ∃ (C' : Type) (_ : Fintype C') (v : G → C') (y : Additive B),
      Real.log (Fintype.card C') ≤ 64*(Real.log R)^2 ∧ y ≠ 0 ∧
      l y.toMul.val ≤ (Z:ℝ)^276 ∧ (∀ χ ∈ P, ‖χ y‖ ≤ (Z:ℝ)⁻¹^40) ∧
      Layers.term (Subgroup.closure (diff T (fun g => (c g,v g)))) j ≤
        Subgroup.centralizer {y.toMul.val} := by
  classical
  let _ := Fintype.ofFinite (ambient B)
  obtain ⟨J,e,σ,M,a⟩ := read_blocks B A chart gap
  let _ : Finite J := Finite.of_surjective e a.action.onto
  let _ := Fintype.ofFinite J
  let _ : Nonempty J := Nonempty.map e inferInstance
  have few := (Fintype.card_le_of_surjective e a.action.onto).trans dim
  obtain ⟨C',fin,v,n,τ,cost,d,finish⟩ :=
    refine_words large lo slow size few (block_mass_nonneg e) (block_mass_sum e)
      T small c eq depth trivial (a.compatible norm)
  have geom : Geometry V l := ⟨zero,mem,nn⟩
  obtain ⟨y,ne,short,fixed,smallTests⟩ :=
    a.fixed geom d large lo slow size dim P test caseSplit
  exact ⟨C',fin,v,y,cost,ne,short,smallTests,finish y fixed⟩

end BabaiDiameter.LogLog.Frozen
