import BabaiDiameter.Width.Degree

/-! A scalar Fourier bound on nontrivial irreducible representations. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Matrix Finset Moments UnitaryRep
open scoped commutatorElement ComplexConjugate
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law G} {a b : ℝ}
variable [Fintype G]

structure Mix (μ : Law G) (a : ℝ) : Prop where
  central : Central μ
  nn : 0 ≤ a
  bound : ∀ (d : ℕ) (ρ : UnitaryRep G (Fin d)), ρ.IsIrreducible → Active ρ →
    ∃ c : ℂ, transform μ ρ = c • (1 : Matrix _ _ ℂ) ∧ ‖c‖ ≤ a

theorem mix_uniform (nn : 0 ≤ a) : Mix (unif G) a where
  central := central_uniform
  nn := nn
  bound _ ρ irr act := ⟨0,by rw [no_mean ρ irr act,zero_smul],by rw [norm_zero]; exact nn⟩

theorem Mix.product (h : Mix μ a) (k : Mix ν b) : Mix (convolve μ ν) (a*b) := by
  refine ⟨h.central.product k.central,mul_nonneg h.nn k.nn,?_⟩
  intro d ρ irr act
  obtain ⟨s,p,le⟩ := h.bound d ρ irr act
  obtain ⟨t,q,le'⟩ := k.bound d ρ irr act
  refine ⟨s*t,?_,?_⟩
  · rw [transform_product,p,q,Matrix.smul_mul,Matrix.one_mul,mul_smul]
  · rw [norm_mul]
    exact mul_le_mul le le' (norm_nonneg _) h.nn

theorem Mix.mono (h : Mix μ a) (le : a ≤ b) : Mix μ b := by
  refine ⟨h.central,h.nn.trans le,?_⟩
  intro d ρ irr act
  obtain ⟨s,p,lt⟩ := h.bound d ρ irr act
  exact ⟨s,p,lt.trans le⟩

theorem Mix.diff (h : Mix μ a) {d : ℕ} (ρ : UnitaryRep G (Fin d)) (irr : ρ.IsIrreducible) :
    ∃ c : ℂ, transform μ ρ - transform (unif G) ρ = c • (1 : Matrix _ _ ℂ) ∧ ‖c‖ ≤ a := by
  by_cases act : Active ρ
  · rw [no_mean ρ irr act,sub_zero]; exact h.bound d ρ irr act
  exact ⟨0,by rw [inactive ρ act,inactive ρ act,sub_self,zero_smul],by rw [norm_zero]; exact h.nn⟩

end BabaiDiameter.Width
