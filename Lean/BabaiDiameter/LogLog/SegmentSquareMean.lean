import BabaiDiameter.LogLog.QuantumBlocksMain

/-! Ordered finite averages of matrices. Conditioning the joint law of
both inputs and the conjugator preserves a useful upper bound. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I X Y : Type}

theorem mean_add (μ : Law X) (A B : X → Matrix I I ℂ) :
    mean μ (fun i => A i + B i) = mean μ A + mean μ B := by
  simp only [mean,smul_add,sum_add_distrib]

theorem mean_smul (μ : Law X) (a : ℝ) (A : X → Matrix I I ℂ) :
    mean μ (fun i => a • A i) = a • mean μ A := by
  rw [mean,mean,smul_sum]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem mean_prod (μ : Law X) (ν : Law Y) (A : X × Y → Matrix I I ℂ) :
    mean (μ.prod ν) A = mean μ (fun i => mean ν fun j => A (i,j)) := by
  ext i j
  apply Complex.ext
  · simp only [mean_re,Law.ex_prod]
  · simp only [mean_im,Law.ex_prod]

theorem mean_prod' (μ : Law X) (ν : Law Y) (A : X × Y → Matrix I I ℂ) :
    mean (μ.prod ν) A = mean ν (fun j => mean μ fun i => A (i,j)) := by
  ext i j
  apply Complex.ext
  · simp only [mean_re,Law.ex_prod']
  · simp only [mean_im,Law.ex_prod']

variable [Fintype I]

theorem mean_mono (μ : Law X) {A B : X → Matrix I I ℂ}
    (h : ∀ i ∈ μ.support, A i ≤ B i) :
    mean μ A ≤ mean μ B :=
  sum_le_sum fun i hi => smul_le_smul_of_nonneg_left (h i hi) (μ.mass_nonneg _)

theorem mean_pos (μ : Law X) {A : X → Matrix I I ℂ}
    (h : ∀ i ∈ μ.support, 0 ≤ A i) : 0 ≤ mean μ A :=
  sum_nonneg fun i hi => smul_nonneg (μ.mass_nonneg i) (h i hi)

theorem mean_cond (μ : Law X) (E : X → Prop) (p : 9/10 ≤ μ.pr E)
    {A : X → Matrix I I ℂ} (h : ∀ i ∈ μ.support, 0 ≤ A i) :
    mean (μ.cond E) A ≤ (3/2:ℝ) • mean μ A := by
  have pos : 0 < μ.pr E := by linarith only [p]
  have cap : 1 ≤ 3/2 * μ.pr E := by linarith only [p]
  unfold mean
  rw [smul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (μ.support_cond_subset E)
    (fun i hi _ => smul_nonneg (by norm_num : (0:ℝ) ≤ 3/2)
      (smul_nonneg (μ.mass_nonneg _) (h i hi))))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a,b⟩ := (Law.mem_support_cond pos).mp hi
  rw [Law.mass_cond pos,ite_eq_left b,smul_smul]
  apply smul_le_smul_of_nonneg_right _ (h i a)
  rw [div_le_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_right cap (μ.mass_nonneg i)]

theorem mean_trace (μ : Law X) (A : X → Matrix I I ℂ) :
    (mean μ A).trace.re = μ.ex fun i => (A i).trace.re := by
  simp only [mean,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    Law.ex_eq_sum_support]

theorem trace_mono {A B : Matrix I I ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have p := (Matrix.le_iff.mp h).re_trace_nonneg
  rw [trace_sub,RCLike.re_to_complex,Complex.sub_re] at p
  exact sub_nonneg.mp p

end Squares
end BabaiDiameter.LogLog.Bridge
