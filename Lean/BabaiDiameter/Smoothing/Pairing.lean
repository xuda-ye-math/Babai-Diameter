import BabaiDiameter.Walk.Symmetric
import BabaiDiameter.Foundations.States

/-! The real Hilbert-Schmidt pairing and finite matrix averages. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real
open scoped ComplexOrder
variable {I α : Type*} [Fintype I] [Fintype α]

noncomputable def hs (A B : Matrix I I ℂ) : ℝ := (Aᴴ*B).trace.re

omit [Fintype α] in
theorem hs_self (A : Matrix I I ℂ) : hs A A = A.frobeniusNorm ^ 2 :=
  (frobeniusNorm_sq_eq_re_trace A).symm

theorem hs_sub_sq (A B : Matrix I I ℂ) :
    (A-B).frobeniusNorm^2 = A.frobeniusNorm^2 - 2 * hs A B + B.frobeniusNorm^2 :=
  frobeniusNorm_sub_sq _ _

theorem hs_comm (A B : Matrix I I ℂ) : hs A B = hs B A := by
  have h := congrArg (· ^ 2) (frobeniusNorm_sub_comm A B)
  rw [hs_sub_sq,hs_sub_sq] at h
  linarith only [h]

theorem hs_sub (A B C : Matrix I I ℂ) : hs A (B-C) = hs A B - hs A C := by
  simp [hs,mul_sub]

theorem sub_hs (A B C : Matrix I I ℂ) : hs (A-B) C = hs A C - hs B C := by
  simp [hs,sub_mul]

theorem hs_le (A B : Matrix I I ℂ) : hs A B ≤ A.frobeniusNorm * B.frobeniusNorm := by
  have le := norm_trace_mul_le_frobeniusNorm Aᴴ B
  rw [frobeniusNorm_conjTranspose] at le
  exact (Complex.re_le_norm _).trans le

theorem hs_ext {A B : Matrix I I ℂ} (h : ∀ M, hs A M = hs B M) : A = B := by
  have eq : (A-B).frobeniusNorm^2 = 0 := by
    rw [← hs_self,sub_hs,h,sub_self]
  exact sub_eq_zero.mp (frobeniusNorm_eq_zero.mp (sq_eq_zero_iff.mp eq))

noncomputable def matMean (μ : Law α) (f : α → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ x, μ.mass x • f x

theorem hs_matMean (μ : Law α) (f : α → Matrix I I ℂ) (T : Matrix I I ℂ) :
    hs (matMean μ f) T = μ.ex (fun x => hs (f x) T) := by
  simp only [hs,matMean,conjTranspose_sum,conjTranspose_smul,star_trivial,Matrix.sum_mul,
    Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    Law.ex_eq_sum_mass]

theorem matMean_const (μ : Law α) (T : Matrix I I ℂ) :
    matMean μ (fun _ => T) = T := by
  apply hs_ext
  intro B
  rw [hs_matMean,Law.ex_const]

omit [Fintype I] in
theorem matMean_sub (μ : Law α) (f g : α → Matrix I I ℂ) :
    matMean μ (fun x => f x - g x) = matMean μ f - matMean μ g := by
  simp only [matMean,smul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem matMean_pos {f : α → Matrix I I ℂ} (μ : Law α) (h : ∀ x, (f x).PosSemidef) :
    (matMean μ f).PosSemidef :=
  posSemidef_sum _ fun x _ => (h x).smul (μ.mass_nonneg x)

theorem trace_matMean (μ : Law α) (f : α → Matrix I I ℂ) :
    (matMean μ f).trace.re = μ.ex fun x => (f x).trace.re := by
  simp only [matMean,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_mass]

theorem norm_matMean (μ : Law α) (f : α → Matrix I I ℂ) :
    (matMean μ f).frobeniusNorm ≤ μ.ex fun x => (f x).frobeniusNorm := by
  unfold matMean
  apply (frobeniusNorm_sum_le _ _).trans_eq
  simp only [frobeniusNorm_real_smul,abs_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_mass]

omit [Fintype α] in
theorem sq_expect_le (μ : Law α) (f : α → ℝ) : (μ.ex f)^2 ≤ μ.ex (fun x => f x^2) := by
  simpa only [mul_one,one_pow,Law.ex_const] using μ.ex_mul_sq_le f (fun _ => 1)

theorem sq_norm_matMean (μ : Law α) (f : α → Matrix I I ℂ) :
    (matMean μ f).frobeniusNorm^2 ≤ μ.ex fun x => (f x).frobeniusNorm^2 :=
  (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (norm_matMean μ f) 2).trans (sq_expect_le μ _)

end BabaiDiameter
