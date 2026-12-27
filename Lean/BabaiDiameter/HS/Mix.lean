import BabaiDiameter.HS.Average

/-! Horizontal concatenation with square-root weights realizes the scalar mixture exactly. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix Finset Moments Real
open scoped ComplexConjugate
variable {α I J K : Type*} (μ : Law α) (f g : α → Matrix I J ℂ)

noncomputable def mix (μ : Law α) (f : α → Matrix I J ℂ) : Matrix I (α × J) ℂ :=
  Matrix.of fun i p => (√(μ.mass p.1):ℂ) * f p.1 i p.2

theorem mul_mix [Fintype I] (A : Matrix K I ℂ) :
    A * mix μ f = mix μ (fun a => A * f a) := by
  ext i p
  simp only [mix,Matrix.mul_apply,Matrix.of_apply,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mix_add : mix μ (fun a => f a + g a) = mix μ f + mix μ g := by
  ext i p
  simp only [mix,Matrix.add_apply,Matrix.of_apply,mul_add]

theorem mix_sub : mix μ (fun a => f a - g a) = mix μ f - mix μ g := by
  ext i p
  simp only [mix,Matrix.sub_apply,Matrix.of_apply,mul_sub]

theorem mix_smul (t : ℝ) : mix μ (fun a => t • f a) = t • mix μ f := by
  ext i p
  simp only [mix,Matrix.smul_apply,Matrix.of_apply,Complex.real_smul,mul_left_comm (t:ℂ)]

variable [Fintype α] [Fintype I] [Fintype J]

theorem cx_all (u : α → ℂ) : cx μ u = ∑ a, (μ.mass a:ℂ)*u a := by
  apply sum_subset (subset_univ _)
  intro a _ ha
  rw [Law.mass_eq_zero ha,Complex.ofReal_zero,zero_mul]

theorem pair_mix : pair (mix μ f) (mix μ g) = cx μ (fun a => pair (f a) (g a)) := by
  simp only [pair,trace,diag_apply,Fintype.sum_prod_type,cx_all,mix,Matrix.of_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,map_mul,Complex.conj_ofReal,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have e : (√(μ.mass a):ℂ)^2 = (μ.mass a:ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt (μ.mass_nonneg _)]
  linear_combination (conj (f a i j) * g a i j) * e

theorem dot_mix : dot (mix μ f) (mix μ g) = μ.ex (fun a => dot (f a) (g a)) := by
  rw [dot,pair_mix,cx_re]
  rfl

theorem mix_sq : (mix μ f).frobeniusNorm^2 = μ.ex (fun a => (f a).frobeniusNorm^2) := by
  simp only [← dot_self,dot_mix]

theorem mix_unit (h : ∀ a ∈ μ.support, (f a).frobeniusNorm = 1) :
    (mix μ f).frobeniusNorm = 1 := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp
  rw [mix_sq,← μ.ex_const ((1:ℝ)^2)]
  exact μ.ex_congr_support fun a ha => congrArg (·^2) (h a ha)

end BabaiDiameter.HS
