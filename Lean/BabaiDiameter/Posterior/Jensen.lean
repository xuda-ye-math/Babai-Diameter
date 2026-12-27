import BabaiDiameter.Moments.Complex
import Shared.LinearAlgebra.Convexity

/-! Jensen estimates for moments and the triangle inequality with a constant error. -/
set_option autoImplicit false
namespace BabaiDiameter.Posterior
open Moments
variable {α : Type*} (μ : Law α) {f g : α → ℝ} {t b : ℝ} {j : ℕ}

theorem ex_pow (j : ℕ) (nn : ∀ a ∈ μ.support, 0 ≤ f a) :
    μ.ex f ^ j ≤ μ.ex (fun a => f a ^ j) := by
  simp only [Law.ex_eq_sum_support]
  exact (convexOn_pow j).map_sum_le (w := μ.mass) (p := f)
    (fun i _ => μ.mass_nonneg i) (μ.sum_mass_of_subset (by exact fun _ hi => hi)) nn

theorem cx_pow (j : ℕ) (v : α → ℂ) :
    ‖cx μ v‖ ^ j ≤ μ.ex (fun a => ‖v a‖ ^ j) :=
  (pow_le_pow_left₀ (norm_nonneg _) (cx_norm _ _) _).trans
    (ex_pow _ _ fun _ _ => norm_nonneg _)

theorem moment_mean (jp : j ≠ 0) (tn : 0 ≤ t)
    (nn : ∀ a ∈ μ.support, 0 ≤ f a) (bd : μ.ex (fun a => f a ^ j) ≤ t ^ j) :
    μ.ex f ≤ t := by
  have n : 0 ≤ μ.ex f := μ.const_le_ex_support nn
  exact (pow_le_pow_iff_left₀ n tn jp).mp ((ex_pow _ _ nn).trans bd)

theorem add_bound (tp : 0 < t) (bn : 0 ≤ b)
    (nn : ∀ a ∈ μ.support, 0 ≤ f a) (gn : ∀ a ∈ μ.support, 0 ≤ g a)
    (err : ∀ a ∈ μ.support, g a ≤ f a + b) (bd : μ.ex (fun a => f a ^ j) ≤ t ^ j) :
    μ.ex (fun a => g a^j) ≤ (t+b)^j := by
  have sp : 0 < t+b := by positivity
  let u := t/(t+b)
  let w := b/(t+b)
  have un : 0 ≤ u := div_nonneg tp.le sp.le
  have wn : 0 ≤ w := div_nonneg bn sp.le
  have uw : u+w = 1 := by rw [show u+w = (t+b)/(t+b) by unfold u w; rw [add_div],div_self sp.ne']
  have point (a : α) (ha : a ∈ μ.support) :
      (g a/(t+b))^j ≤ u*((f a/t)^j)+w := by
    have cs := (convexOn_pow j).2 (show f a/t ∈ Set.Ici 0 from div_nonneg (nn a ha) tp.le)
      (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) un wn uw
    simp only [smul_eq_mul,one_pow,mul_one] at cs
    apply le_trans _ cs
    apply pow_le_pow_left₀ (div_nonneg (gn a ha) sp.le)
    rw [show u * (f a/t) + w = (f a + b)/(t+b) by unfold u w; field_simp]
    exact div_le_div_of_nonneg_right (err a ha) sp.le
  have e := μ.ex_mono_support point
  simp only [div_pow,Law.ex_div_const,Law.ex_add,Law.ex_const_mul,Law.ex_const] at e
  apply (div_le_one (pow_pos sp _)).mp
  apply e.trans
  rw [← uw]
  exact add_le_add_left (mul_le_of_le_one_right un ((div_le_one (pow_pos tp _)).mpr bd)) _

end BabaiDiameter.Posterior
