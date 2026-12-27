import BabaiDiameter.Walk.Geometric

/-! Convolution of two geometric laws on the same alphabet. The formula
follows directly from the two renewal equations, without exchanging a double sum. -/
set_option autoImplicit false
namespace BabaiDiameter
open Finset
variable {G : Type*} [Group G] [Fintype G] {a b : ℝ}
  (σ : Law G) (ha : 1 < a) (hb : 1 < b)

theorem geometric_mass_left (x : G) :
    (geometric σ ha).mass x = (1/a) * (Law.pure (1:G)).mass x +
      survival a * (convolve σ (geometric σ ha)).mass x := by
  classical
  simp only [Law.mass,Law.pr_eq]
  exact geometric_renewal σ ha _

theorem geometric_mass_right (x : G) :
    (geometric σ ha).mass x = (1/a) * (Law.pure (1:G)).mass x +
      survival a * (convolve (geometric σ ha) σ).mass x := by
  classical
  simp only [Law.mass,Law.pr_eq]
  exact geometric_renewal_right σ ha _

theorem geometric_conv_left (μ : Law G) (x : G) :
    (convolve μ (geometric σ ha)).mass x = 1/a * μ.mass x +
      survival a * (convolve μ (convolve σ (geometric σ ha))).mass x := by
  rw [mass_convolve]
  conv_lhs => arg 2; ext g; rw [geometric_mass_left]
  rw [Law.ex_add,Law.ex_const_mul,Law.ex_const_mul,← mass_convolve,convolve_one,
    ← mass_convolve]

theorem geometric_conv_right (μ : Law G) (x : G) :
    (convolve (geometric σ hb) μ).mass x = 1/b * μ.mass x +
      survival b * (convolve (geometric σ hb) (convolve σ μ)).mass x := by
  rw [mass_convolve, geometric_renewal_right]
  simp only [inv_one,one_mul, ← mass_convolve, convolve_assoc]

theorem geometric_resolvent (x : G) :
    (a-b) * (convolve (geometric σ hb) (geometric σ ha)).mass x =
      (a-1) * (geometric σ ha).mass x - (b-1) * (geometric σ hb).mass x := by
  have l := geometric_conv_left σ ha (geometric σ hb) x
  have r := geometric_conv_right σ hb (geometric σ ha) x
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  unfold survival at l r
  field_simp at l r
  linear_combination (1-b) * l + (a-1) * r

theorem geometric_domination (lt : b < a) :
    Dominated (convolve (geometric σ hb) (geometric σ ha))
      (geometric σ ha) ((1-b/a)⁻¹) := by
  intro x
  have ap : 0 < a := by linarith
  have bp : 0 < a-b := by linarith
  rw [show (1-b/a)⁻¹ = a/(a-b) by field_simp,div_mul_eq_mul_div,le_div_iff₀ bp,mul_comm,
    geometric_resolvent]
  linarith only [(geometric σ ha).mass_nonneg x,
    mul_nonneg (sub_nonneg.mpr hb.le) ((geometric σ hb).mass_nonneg x)]

theorem geometric_double :
    Dominated (convolve (geometric σ ha) (geometric σ (show 1 < 2*a by linarith)))
      (geometric σ (show 1 < 2*a by linarith)) 2 := by
  have p : 0 < a := by linarith
  apply (geometric_domination σ (show 1 < 2*a by linarith) ha (by linarith)).mono
  rw [show a/(2*a) = 1/2 by field_simp]
  norm_num

end BabaiDiameter
