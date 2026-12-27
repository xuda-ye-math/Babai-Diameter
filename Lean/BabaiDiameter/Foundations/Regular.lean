import BabaiDiameter.Reduction.Window
import Shared.Algebra.Representations.Basic

/-! Centering and complexification of counting-measure displacement.
The short conjugator estimate holds on the entire regular module, since a
constant shift has no displacement and the imaginary part cannot reduce it. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G]

noncomputable def centerVector (z : G → ℝ) (x : G) : ℝ :=
  z x - (∑ g, z g) / Fintype.card G

theorem centerVector_zero (z : G → ℝ) : ∑ x, centerVector z x = 0 := by
  have p : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [centerVector, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ p, sub_self]

theorem centerVector_contract (z : G → ℝ) : l2Norm (centerVector z) ≤ l2Norm z := by
  let m := (∑ g, z g) / (Fintype.card G : ℝ)
  rw [l2Norm_le_iff (l2Norm_nonneg _), l2Norm_sq]
  have add : ∀ x, z x ^ 2 = centerVector z x ^ 2 + 2*m * centerVector z x + m^2 := by
    intro x
    unfold centerVector m
    ring
  simp only [Real.norm_eq_abs, sq_abs]
  conv_rhs => arg 2; ext x; rw [add]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, centerVector_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem displacement_center (v z : G → ℝ) (g : G) :
    displacement (v + centerVector z) g = displacement (v + z) g := by
  apply congrArg l2Norm
  funext x
  simp only [Pi.add_apply, centerVector]
  ring

theorem Critical.movement_all [IsSimpleGroup G] {k X : ℝ} {S T : Finset G} {v : G → ℝ}
    (h : Critical k X S v) (gen : Subgroup.closure (T : Set G) = ⊤)
    {x : G} (hx : x ≠ 1) {z : G → ℝ} (hz : l2Norm z ≤ l2Norm v / 4) :
    ∃ g ∈ ball T (⌈2 * X⌉₊ : ℝ), 3 * budgetRadius k X S / (4 * budgetCap k X) ≤
      displacement (v + z) (g * x * g⁻¹) := by
  obtain ⟨g,hg,le⟩ := h.short_movement gen hx ((centerVector_contract z).trans hz)
    (centerVector_zero z)
  exact ⟨g,hg,le.trans_eq (displacement_center _ _ _)⟩

omit [Group G] in
theorem l2_real_part (z : G → ℂ) : l2Norm (fun x => (z x).re) ≤ l2Norm z := by
  rw [l2Norm_le_iff (l2Norm_nonneg _), l2Norm_sq]
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

noncomputable def complexVector (v : G → ℝ) : G → ℂ := fun x => v x

omit [Group G] in
theorem complexVector_norm (v : G → ℝ) : l2Norm (complexVector v) = l2Norm v :=
  l2Norm_ofReal (𝕜 := ℂ) v

variable [DecidableEq G]

theorem regular_matrix (g : G) (z : G → ℂ) :
    (UnitaryRep.ofMulAction G G g - 1) *ᵥ z = fun y => z (g⁻¹ * y) - z y := by
  rw [sub_mulVec, one_mulVec, UnitaryRep.ofMulAction_mulVec]
  rfl

theorem regular_displacement (v : G → ℝ) (g : G) :
    l2Norm ((UnitaryRep.ofMulAction G G g - 1) *ᵥ complexVector v) = displacement v g := by
  rw [regular_matrix, displacement, ← complexVector_norm (fun x => v (g⁻¹*x)-v x)]
  apply congrArg l2Norm
  funext x
  simp only [complexVector, Complex.ofReal_sub]

theorem Critical.movement_complex [IsSimpleGroup G] {k X : ℝ} {S T : Finset G} {v : G → ℝ}
    (h : Critical k X S v) (gen : Subgroup.closure (T : Set G) = ⊤)
    {x : G} (hx : x ≠ 1) {z : G → ℂ} (hz : l2Norm z ≤ l2Norm (complexVector v) / 4) :
    ∃ g ∈ ball T (⌈2 * X⌉₊ : ℝ), 3 * budgetRadius k X S / (4 * budgetCap k X) ≤
      l2Norm ((UnitaryRep.ofMulAction G G (g * x * g⁻¹) - 1) *ᵥ (complexVector v + z)) := by
  rw [complexVector_norm] at hz
  obtain ⟨g,hg,le⟩ := h.movement_all gen hx ((l2_real_part z).trans hz)
  refine ⟨g,hg,le.trans ?_⟩
  rw [regular_matrix]
  apply le_trans _ (l2_real_part _)
  simp only [displacement, complexVector, Pi.add_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  exact le_rfl

end BabaiDiameter
