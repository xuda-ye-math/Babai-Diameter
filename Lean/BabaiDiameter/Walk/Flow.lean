import BabaiDiameter.Walk.Tilt

/-! Renewal for the two marginals of the edge measure. The difference of
the marginals records precisely the initial and final laws. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset
namespace Tilt
variable {G : Type*} [Group G] [Fintype G] {a B : ℝ} {σ τ : Law G}
  (T : Tilt σ τ a B)

noncomputable def occupation (g : G) := a * T.base.mass g * T.potential g
noncomputable def edge (g s : G) :=
  a * survival a * T.base.mass g * σ.mass s * T.potential (s*g)

theorem occupation_nonneg (g : G) : 0 ≤ T.occupation g :=
  mul_nonneg (mul_nonneg T.positive.le (T.base.mass_nonneg _)) (T.potential_nonneg _)

theorem edge_nonneg (g s : G) : 0 ≤ T.edge g s :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg T.positive.le (survival_pos T.scale).le)
    (T.base.mass_nonneg _)) (σ.mass_nonneg _)) (T.potential_nonneg _)

theorem outgoing (g : G) :
    ∑ s, T.edge g s + τ.mass g = T.occupation g := by
  have ap := T.positive
  have eq := T.potential_eq g
  rw [Law.ex_eq_sum_mass] at eq
  unfold occupation edge
  simp only [mul_assoc, ← mul_sum]
  rw [eq, ← T.density_cancel g]
  field_simp
  ring

theorem incoming (g : G) :
    ∑ s, T.edge (s⁻¹*g) s + (Law.pure (1:G)).mass g = T.occupation g := by
  classical
  have ap := T.positive
  have eq := geometric_mass_left σ T.scale g
  rw [mass_convolve,Law.ex_eq_sum_mass] at eq
  change T.base.mass g = 1/a * _ + survival a * ∑ s, σ.mass s * T.base.mass (s⁻¹*g) at eq
  have one : (Law.pure (1:G)).mass g = (Law.pure (1:G)).mass g * T.potential g := by
    by_cases e : g = 1
    · rw [e,T.potential_one,mul_one]
    simp [Law.mass_pure,Ne.symm e]
  unfold occupation edge
  simp only [mul_inv_cancel_left, ← sum_mul]
  rw [one,eq]
  simp only [mul_assoc, ← mul_sum]
  simp_rw [mul_comm (T.base.mass _) (σ.mass _)]
  field_simp
  ring

theorem row_le (g : G) : ∑ s, T.edge g s ≤ T.occupation g :=
  (le_add_of_nonneg_right (τ.mass_nonneg _)).trans_eq (T.outgoing _)

theorem balance (f : G → ℝ) :
    ∑ g, ∑ s, T.edge g s * (f (s*g) - f g) = τ.ex f - f 1 := by
  have shift (s : G) : ∑ g, T.edge g s * f (s*g) = ∑ g, T.edge (s⁻¹*g) s * f g :=
    Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun g => by simp)
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm]
  simp_rw [shift]
  rw [sum_comm]
  simp only [← sum_mul,eq_sub_of_add_eq (T.incoming _),eq_sub_of_add_eq (T.outgoing _)]
  simp only [sub_mul,sum_sub_distrib, ← Law.ex_eq_sum_mass,Law.ex_pure]
  ring

end Tilt
end BabaiDiameter
