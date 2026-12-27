import BabaiDiameter.Moments.Complex

/-! Difference laws and the Gram matrix of their translated mass functions. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Real
variable {G : Type*} [Group G] (μ : Law G) {A F : Finset G}

noncomputable def diffLaw (μ : Law G) : Law G :=
  (μ.prod μ).map fun u => u.1⁻¹ * u.2

noncomputable def shifted (μ : Law G) (s : G) : Law G :=
  μ.map fun u => u * s⁻¹

theorem diff_inv (x : G) : (diffLaw μ).mass x⁻¹ = (diffLaw μ).mass x := by
  rw [diffLaw,Law.mass_map,Law.mass_map,Law.pr_prod,Law.pr_prod']
  apply μ.ex_congr
  intro a
  apply μ.pr_congr
  intro b
  simpa using (inv_inj (a := a⁻¹ * b) (b := x⁻¹)).symm

theorem diff_one : (diffLaw μ).mass 1 = μ.ex μ.mass := by
  rw [diffLaw,Law.mass_map,Law.pr_prod]
  apply μ.ex_congr
  intro a
  apply μ.pr_congr
  intro b
  simp only [inv_mul_eq_iff_eq_mul,mul_one]

theorem diff_unif_one (a : A.Nonempty) :
    (diffLaw (unifOn A a)).mass 1 = 1 / (A.card:ℝ) := by
  classical
  rw [diff_one,← (unifOn A a).ex_const (1 / (A.card:ℝ))]
  apply Law.ex_congr_support
  rw [support_unifOn]
  intro g hg
  rw [mass_unifOn,ite_eq_left hg]

theorem shifted_subset (s : G) (h : ∀ u ∈ μ.support, u*s⁻¹ ∈ F) :
    (shifted μ s).support ⊆ F := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Law.mem_support_map.mp hz
  exact h u hu

theorem diff_gram (s t : G) (h : (shifted μ s).support ⊆ F) :
    ∑ z ∈ F, (shifted μ s).mass z * (shifted μ t).mass z =
      (diffLaw μ).mass (s⁻¹*t) := by
  rw [← Law.ex_eq_sum_of_subset _ h,shifted,Law.ex_map,diffLaw,Law.mass_map,Law.pr_prod]
  apply μ.ex_congr
  intro a
  apply μ.pr_congr
  intro b
  change b * t⁻¹ = a * s⁻¹ ↔ a⁻¹ * b = s⁻¹ * t
  rw [mul_inv_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,mul_assoc]

end BabaiDiameter.Conjugacy
