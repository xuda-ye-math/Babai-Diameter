import BabaiDiameter.Walk.Lifetime
import BabaiDiameter.Walk.Transfer

/-! Normalized occupation law and its endpoint comparison. -/
set_option autoImplicit false
namespace BabaiDiameter.Tilt
open Real Finset
variable {G : Type*} [Group G] [Fintype G] {a B M : ℝ} {σ τ : Law G}
  (T : Tilt σ τ a B) (p : 0 < M) (budget : T.total ≤ M)

noncomputable def padded (p : 0 < M) (budget : T.total ≤ M) : Law G :=
  Law.ofMass (fun g => (T.occupation g + (M - T.total) * T.base.mass g) / M)
    (fun g => div_nonneg (add_nonneg (T.occupation_nonneg _)
      (mul_nonneg (sub_nonneg.mpr budget) (T.base.mass_nonneg _))) p.le)
    (by rw [← sum_div,sum_add_distrib,← mul_sum,Law.sum_mass,mul_one,← total,add_sub_cancel,
          div_self p.ne'])

theorem padded_mass (g : G) :
    (T.padded p budget).mass g = (T.occupation g + (M - T.total) * T.base.mass g) / M :=
  Law.mass_ofMass _ _ _ _

theorem padded_domination (aM : a ≤ M) (hB : 0 ≤ B) :
    Dominated (T.padded p budget) T.base (2 * exp B) := by
  intro g
  have t : 0 ≤ T.total := sum_nonneg fun _ _ => T.occupation_nonneg _
  have cp := T.base.mass_nonneg g
  have u : T.occupation g ≤ M * T.base.mass g * exp B :=
    mul_le_mul (mul_le_mul_of_nonneg_right aM cp) (T.potential_le _)
      (T.potential_nonneg _) (mul_nonneg p.le cp)
  have l : (M-T.total) * T.base.mass g ≤ M * T.base.mass g * exp B :=
    (mul_le_mul_of_nonneg_right (sub_le_self M t) cp).trans
      (le_mul_of_one_le_right (mul_nonneg p.le cp) (one_le_exp hB))
  rw [T.padded_mass,div_le_iff₀ p]
  linarith only [l,u]

theorem occupation_le (w : G → ℝ) (nw : ∀ g, 0 ≤ w g) :
    ∑ g, T.occupation g * w g ≤ M * (T.padded p budget).ex w := by
  rw [Law.ex_eq_sum_mass,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_assoc,T.padded_mass,mul_div_cancel₀ _ p.ne']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr budget) (T.base.mass_nonneg _))) (nw _)

theorem transfer (symm : SymmetricLaw σ) (hB : 0 ≤ B) (f w : G → ℝ)
    (h : ∀ g s, 0 < σ.mass s → (f (s*g) - f g)^2 ≤ w g) (nw : ∀ g, 0 ≤ w g) :
    (τ.ex f - f 1)^2 ≤ (2*B + log (Fintype.card G)) * (M * (T.padded p budget).ex w) := by
  have pos : 0 ≤ log (Fintype.card G) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α:=G))
  exact (T.endpoint_envelope symm hB f w h nw).trans
    (mul_le_mul_of_nonneg_left (T.occupation_le p budget w nw) (by positivity))

end BabaiDiameter.Tilt
