import BabaiDiameter.LogLog.WindowBaseInitial
import BabaiDiameter.LogLog.WindowBaseFloor

/-! Local short conjugates witness failure of centralization of the normal closure. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Vtlean.NonVN
open scoped commutatorElement

theorem moves {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {k X : ℝ} {U : ℕ} {S : Finset G} (reg : Regime k X) (_large : 100 ≤ U)
    (le : (U : ℝ) ≤ X) (_adm : Admissible S)
    (vol : Real.log ((ball S (radiusScale k X ^ 3000)).card : ℝ) ≤ (U : ℝ))
    {A : Finset G} (aa : Admissible A) (sub : A ⊆ ball S (radiusScale k X ^ 1902))
    (central : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∀ y ∈ ball S (radiusScale k X ^ 2000), y ≠ 1 →
        y ∉ Subgroup.centralizer (Subgroup.normalClosure ({x} : Set G) : Set G)) :
    ∀ x ∈ ball A (radiusScale k X ^ 2), ∀ y ∈ ball A (radiusScale k X ^ 2),
      x ≠ 1 → y ≠ 1 → ∃ g ∈ ball A (⌈2 * X⌉₊ : ℝ), ⁅x, g * y * g⁻¹⁆ ≠ 1 := by
  intro x hx y hy nx ny
  have sub' := Base.short_inclusion reg sub
  by_contra! no
  apply central y (sub' hy) ny x (sub' hx) nx
  rw [← Base.short_closure reg (vol.trans le) aa sub hy, stage, Subgroup.centralizer_closure]
  apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
  rintro _ ⟨g, hg, t, ht, rfl⟩
  rw [Set.mem_singleton_iff.mp ht]
  exact no g hg

end BabaiDiameter.LogLog.Window
