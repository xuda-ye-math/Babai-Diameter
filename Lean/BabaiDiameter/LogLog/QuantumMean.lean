import BabaiDiameter.LogLog.QuantumContinuity
import Shared.Probability.Product

/-! Matrix expectations when the outcome space is infinite and the law is finite. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ J α β : Type*}

def mean (μ : Law α) (A : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a ∈ μ.support, μ.mass a • A a

variable (μ : Law α)

theorem mean_re (A : α → Matrix ι ι ℂ) (i j : ι) :
    (mean μ A i j).re = μ.ex (fun a => (A a i j).re) := by
  simp only [mean,Matrix.sum_apply,Complex.re_sum,Matrix.smul_apply,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_support]

theorem mean_im (A : α → Matrix ι ι ℂ) (i j : ι) :
    (mean μ A i j).im = μ.ex (fun a => (A a i j).im) := by
  simp only [mean,Matrix.sum_apply,Complex.im_sum,Matrix.smul_apply,Complex.smul_im,
    smul_eq_mul,Law.ex_eq_sum_support]

theorem mean_map (f : α → β) (B : β → Matrix ι ι ℂ) :
    mean (μ.map f) B = mean μ (fun a => B (f a)) := by
  ext i j
  apply Complex.ext
  · rw [mean_re,mean_re,Law.ex_map]
  · rw [mean_im,mean_im,Law.ex_map]

theorem mean_bind (ν : α → Law β) (B : β → Matrix ι ι ℂ) :
    mean (μ.bind ν) B = mean μ (fun a => mean (ν a) B) := by
  ext i j
  apply Complex.ext
  · simp only [mean_re,Law.ex_bind]
  · simp only [mean_im,Law.ex_bind]

theorem mean_const (B : Matrix ι ι ℂ) : mean μ (fun _ => B) = B := by
  rw [mean,← Finset.sum_smul,μ.sum_support_mass,one_smul]

theorem mean_avg [Fintype α] (A : α → Matrix ι ι ℂ) : mean μ A = avg μ A :=
  Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [Law.mass_eq_zero ha,zero_smul]

theorem mean_congr {A B : α → Matrix ι ι ℂ} (h : ∀ a ∈ μ.support, A a = B a) :
    mean μ A = mean μ B :=
  Finset.sum_congr rfl fun a ha => by rw [h a ha]

variable [Fintype ι]

theorem State.mean {A : α → Matrix ι ι ℂ} (h : ∀ a ∈ μ.support, State (A a)) :
    State (mean μ A) := by
  refine ⟨posSemidef_sum _ fun a ha => (h a ha).1.smul (μ.mass_nonneg a),?_⟩
  rw [Quantum.mean,trace_sum]
  calc
    _ = ∑ a ∈ μ.support, μ.mass a • (1:ℂ) :=
      Finset.sum_congr rfl fun a ha => by rw [trace_smul,(h a ha).2]
    _ = _ := by rw [← Finset.sum_smul,μ.sum_support_mass,one_smul]

theorem mean_conj (A : α → Matrix ι ι ℂ) (X : Matrix κ ι ℂ) :
    mean μ (fun a => X * A a * Xᴴ) = X * mean μ A * Xᴴ := by
  simp only [mean,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem channel_mean [Fintype J] (A : α → Matrix ι ι ℂ) (K : J → Matrix κ ι ℂ) :
    channel K (mean μ A) = mean μ (fun a => channel K (A a)) := by
  simp only [mean,channel,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mean_distance [DecidableEq ι] {A B : α → Matrix ι ι ℂ} {δ : ℝ}
    (h : ∀ a ∈ μ.support, (A a - B a).traceNorm ≤ δ) :
    (mean μ A - mean μ B).traceNorm ≤ δ := by
  apply le_trans _ (μ.ex_le_const_support h)
  simp only [mean,← Finset.sum_sub_distrib,← smul_sub,Law.ex_eq_sum_support]
  apply (traceNorm_sum_le _ _).trans
  exact Finset.sum_le_sum fun a _ => by rw [traceNorm_real_smul,abs_of_nonneg (μ.mass_nonneg a)]

end BabaiDiameter.LogLog.Quantum
