import BabaiDiameter.HS.Pair
import BabaiDiameter.Moments.Flux

/-! Rectangular matrix averages and vectorization. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix Finset Moments
variable {α β I J K : Type*} (μ : Law α)
  (f g : α → Matrix I J ℂ)

noncomputable def avg (μ : Law α) (f : α → Matrix I J ℂ) :=
  ∑ a ∈ μ.support, μ.mass a • f a

theorem avg_vec :
    vec (avg μ f) = sumVec μ (fun a => vec (f a)) (fun _ => 1) := by
  funext p
  simp only [vec,avg,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    sumVec,cx,one_mul]

theorem avg_const (A : Matrix I J ℂ) : avg μ (fun _ => A) = A := by
  rw [avg,← Finset.sum_smul,μ.sum_mass_of_subset (fun _ h => h),one_smul]

theorem avg_dot [Fintype I] [Fintype J] (A : Matrix I J ℂ) : dot (avg μ f) A = μ.ex (fun a => dot (f a) A) := by
  simp only [dot,pair,avg,conjTranspose_sum,conjTranspose_smul,star_trivial,
    Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_support]

theorem dot_avg [Fintype I] [Fintype J] (A : Matrix I J ℂ) : dot A (avg μ f) = μ.ex (fun a => dot A (f a)) := by
  rw [dot_swap,avg_dot]
  exact μ.ex_congr fun _ => dot_swap _ _

theorem avg_norm [Fintype I] [Fintype J] : (avg μ f).frobeniusNorm ≤ μ.ex (fun a => (f a).frobeniusNorm) := by
  apply (frobeniusNorm_sum_le _ _).trans_eq
  simp only [frobeniusNorm_real_smul,abs_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_support]

theorem avg_sq [Fintype I] [Fintype J] : (avg μ f).frobeniusNorm^2 ≤ μ.ex (fun a => (f a).frobeniusNorm^2) :=
  (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (avg_norm μ f) 2).trans (μ.ex_sq_le _)

theorem avg_mul [Fintype J] (A : Matrix J K ℂ) : avg μ f * A = avg μ (fun a => f a * A) := by
  simp only [avg,Matrix.sum_mul,Matrix.smul_mul]

theorem mul_avg [Fintype I] (A : Matrix K I ℂ) : A * avg μ f = avg μ (fun a => A * f a) := by
  simp only [avg,Matrix.mul_sum,Matrix.mul_smul]

theorem avg_adj : (avg μ f)ᴴ = avg μ (fun a => (f a)ᴴ) := by
  simp only [avg,conjTranspose_sum,conjTranspose_smul,star_trivial]

theorem avg_sub : avg μ (fun a => f a - g a) = avg μ f - avg μ g := by
  simp only [avg,smul_sub,sum_sub_distrib]

theorem avg_bind [Fintype I] [Fintype J] (ρ : α → Law β) (v : β → Matrix I J ℂ) :
    avg (μ.bind ρ) v = avg μ (fun a => avg (ρ a) v) := by
  apply dot_ext
  intro X
  simp only [avg_dot,Law.ex_bind]

end BabaiDiameter.HS
