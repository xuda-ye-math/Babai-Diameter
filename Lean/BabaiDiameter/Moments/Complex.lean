import Shared.Probability.Basic
import Shared.LinearAlgebra.VectorNorm

/-! Complex expectations for finite laws, without an ambient finiteness assumption. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α β γ : Type*} (μ : Law α) (ν : Law β)

noncomputable def cx (μ : Law α) (f : α → ℂ) :=
  ∑ x ∈ μ.support, (μ.mass x : ℂ) * f x

theorem cx_re (f : α → ℂ) : (cx μ f).re = μ.ex fun x => (f x).re := by
  simp only [cx,Complex.re_sum,Complex.re_ofReal_mul,Law.ex_eq_sum_support]

theorem cx_im (f : α → ℂ) : (cx μ f).im = μ.ex fun x => (f x).im := by
  simp only [cx,Complex.im_sum,Complex.im_ofReal_mul,Law.ex_eq_sum_support]

theorem cx_congr {f g : α → ℂ} (h : ∀ a, f a = g a) : cx μ f = cx μ g :=
  congrArg (cx μ) (funext h)

theorem cx_const (c : ℂ) : cx μ (fun _ => c) = c := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Law.ex_const]

theorem cx_real (f : α → ℝ) : cx μ (fun x => (f x:ℂ)) = (μ.ex f:ℂ) := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Complex.ofReal_re,Complex.ofReal_im,Law.ex_const]

theorem cx_norm (f : α → ℂ) : ‖cx μ f‖ ≤ μ.ex (fun x => ‖f x‖) := by
  apply (norm_sum_le μ.support (fun x => (μ.mass x:ℂ)*f x)).trans_eq
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_support]

theorem cx_conj (f : α → ℂ) : cx μ (fun x => conj (f x)) = conj (cx μ f) := by
  simp only [cx,map_sum,map_mul,Complex.conj_ofReal]

theorem cx_add (f g : α → ℂ) :
    cx μ (fun x => f x + g x) = cx μ f + cx μ g := by
  simp only [cx,mul_add,sum_add_distrib]

theorem cx_sub (f g : α → ℂ) :
    cx μ (fun x => f x - g x) = cx μ f - cx μ g := by
  simp only [cx,mul_sub,sum_sub_distrib]

theorem cx_left (c : ℂ) (f : α → ℂ) :
    cx μ (fun x => c * f x) = c * cx μ f := by
  simp only [cx,mul_sum,mul_left_comm c]

theorem cx_right (f : α → ℂ) (c : ℂ) :
    cx μ (fun x => f x * c) = cx μ f * c := by
  simp only [cx,sum_mul,mul_assoc]

theorem cx_sum (s : Finset β) (f : β → α → ℂ) :
    cx μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cx μ (f i) := by
  simp only [cx,mul_sum]
  exact sum_comm

theorem cx_comm (f : α → β → ℂ) :
    cx μ (fun x => cx ν (f x)) = cx ν (fun y => cx μ (fun x => f x y)) := by
  apply Complex.ext
  · simp only [cx_re]
    exact μ.ex_comm ν _
  · simp only [cx_im]
    exact μ.ex_comm ν _

theorem cx_map (g : α → β) (f : β → ℂ) : cx (μ.map g) f = cx μ (fun x => f (g x)) := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Law.ex_map]

theorem cx_bind (g : α → Law β) (f : β → ℂ) :
    cx (μ.bind g) f = cx μ (fun x => cx (g x) f) := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Law.ex_bind]

theorem cx_prod (f : α × β → ℂ) :
    cx (μ.prod ν) f = cx μ (fun x => cx ν (fun y => f (x,y))) := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Law.ex_prod]

theorem cx_pure (a : α) (f : α → ℂ) : cx (Law.pure a) f = f a := by
  apply Complex.ext <;> simp only [cx_re,cx_im,Law.ex_pure]

theorem norm_as_square (z : ℂ) : conj z * z = (‖z‖^2 : ℝ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem cx_square (f : α → ℂ) :
    cx μ (fun x => conj (f x) * f x) = (μ.ex (fun x => ‖f x‖^2):ℂ) := by
  simp only [norm_as_square,cx_real]

theorem cx_cauchy (f g : α → ℂ) :
    ‖cx μ (fun x => conj (f x)*g x)‖^2 ≤
      μ.ex (fun x => ‖f x‖^2) * μ.ex (fun x => ‖g x‖^2) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (cx_norm μ _) 2) ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact μ.ex_mul_sq_le _ _

end BabaiDiameter.Moments
