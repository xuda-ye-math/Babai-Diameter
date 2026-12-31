import BabaiDiameter.LogLog.WindowDrop

/-! Carry the last witness to an enlarged alphabet. The newly selected
center stays close enough to test word length with the initial vector. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
variable {U q : ℕ} {v₀ : G → ℝ}

namespace Entry
variable {s : Setup k X U S v₀} (a : Entry s q)

omit [Fintype G] in
theorem enlarged (A : Finset G) (y : G) (adm : Admissible A) :
    Admissible (insert y (insert y⁻¹ A)) := by
  have sub : A ⊆ insert y (insert y⁻¹ A) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  refine ⟨sub adm.unit,?_,top_unique (adm.generates.ge.trans (Subgroup.closure_mono sub))⟩
  intro g hg
  simp only [Finset.mem_insert] at hg
  rcases hg with rfl|rfl|u
  · simp
  · simp
  exact sub (adm.inv g u)

theorem within {z : G → ℝ} (hz : z ∈ centers a.v (2/X)) :
    l2Norm z ≤ 4/X ∧ l2Norm (a.v+z-v₀) ≤ 1/4 := by
  have xp := s.reg.positive
  have u : l2Norm z ≤ 4/X := by
    have t : l2Norm z ≤ (2/X)*l2Norm a.v := hz
    apply t.trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [a.norm.2]) xp.le
  refine ⟨u,?_⟩
  rw [add_sub_right_comm]
  apply (l2Norm_add_le _ _).trans
  have b : 4/X ≤ 1/8 := (div_le_iff₀ xp).mpr (by linarith only [s.reg.large])
  linarith only [a.close,u,b]

omit [DecidableEq G] in
theorem at_center (v z : G → ℝ) (μ : Law G) (y : G) (b : ℝ) :
    energy (v+z) μ y b 0 = energy v μ y b z := by
  unfold energy quadratic
  rw [add_zero]

theorem detect_letter {y : G} {z : G → ℝ} (near : l2Norm (a.v+z-v₀) ≤ 1/4)
    (top : energy a.v (referenceLaw s.reg a.adm) y (reserve U X q) z ≤
      1/radiusScale k X^4000) : y ∈ ball S (radiusScale k X^1902) := by
  have lo := (pow_le_pow_right₀ s.reg.xpos (by decide : 2 ≤ 6)).trans
    (reserve_bounds s.reg s.room a.t).1
  have e := displacement_at_one s.reg a.adm lo (a.v+z) y
  have sq : displacement (a.v+z) y ^ 2 ≤ 1/radiusScale k X^4000 := by
    apply e.trans
    rw [at_center]
    exact top
  have hi : 1 / radiusScale k X^4000 ≤ 1/100 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith only [s.reg.scale_large]) (le_self_pow₀ s.q1 (by decide)))
  apply s.detect
  have h : displacement (a.v+z) y ≤ 1/4 := by
    nlinarith only [sq.trans hi,sq_nonneg (displacement (a.v+z) y-1/4)]
  linarith only [Base.perturb (a.v+z) v₀ y,h,near]

end Entry
end BabaiDiameter.LogLog.Window
