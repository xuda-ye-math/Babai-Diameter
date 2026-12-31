import BabaiDiameter.LogLog.Quantum
import Shared.LinearAlgebra.TraceNorm
import Shared.LinearAlgebra.Loewner
import Shared.Probability.Expectation

/-! Normalized states, ensembles and their Holevo information. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Set MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {ι κ J Z : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype Z]

def State (A : Matrix ι ι ℂ) : Prop := A.PosSemidef ∧ trace A = 1

def entropy [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  -(trace (A * cfc Real.log A)).re

def avg (μ : Law Z) (A : Z → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ z, μ.mass z • A z

def info [DecidableEq ι] (μ : Law Z) (A : Z → Matrix ι ι ℂ) : ℝ :=
  entropy (avg μ A) - μ.ex (fun z => entropy (A z))

variable {A B : Matrix ι ι ℂ} {T : Z → Matrix ι ι ℂ} (μ : Law Z) (K : J → Matrix κ ι ℂ)

theorem State.re (h : State A) : (trace A).re = 1 := by rw [h.2,Complex.one_re]

theorem State.card_pos (h : State A) : 0 < (Fintype.card ι : ℝ) := by
  apply Nat.cast_pos.mpr
  by_contra! hc
  have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
  have := h.2
  simp [trace] at this

theorem State.avg (h : ∀ z, State (T z)) : State (avg μ T) := by
  refine ⟨posSemidef_sum _ fun z _ => (h z).1.smul (μ.mass_nonneg z),?_⟩
  simp only [Quantum.avg,trace_sum,trace_smul,fun z => (h z).2,← Finset.sum_smul,
    μ.sum_mass,one_smul]

theorem supported_avg (h : ∀ z, State (T z)) {z : Z} (hz : 0 < μ.mass z) :
    supported (T z) (avg μ T) := by
  intro v hv
  unfold avg at hv
  have zero : ∑ j, star v ⬝ᵥ (μ.mass j • T j) *ᵥ v = 0 := by
    rw [← dotProduct_sum, ← sum_mulVec, hv, dotProduct_zero]
  have sub (j : Z) := (h j).1.smul (μ.mass_nonneg j)
  have single := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (sub j).dotProduct_mulVec_nonneg v)).mp zero z (Finset.mem_univ _)
  rw [(sub z).dotProduct_mulVec_zero_iff, Matrix.smul_mulVec, smul_eq_zero] at single
  exact single.resolve_left hz.ne'

omit [Fintype κ] in
theorem channel_avg (T : Z → Matrix ι ι ℂ) :
    channel K (avg μ T) = avg μ (fun z => channel K (T z)) := by
  unfold channel avg
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem avg_trace_mul (T : Z → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    (trace (avg μ T * X)).re = μ.ex fun z => (trace (T z * X)).re := by
  simp only [avg,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,Law.ex_eq_sum_mass]

variable [DecidableEq ι]

theorem State.channel (hk : ∑ j, (K j)ᴴ * K j = 1) (h : State A) : State (channel K A) :=
  ⟨channel_pos K h.1,(trace_channel K hk A).trans h.2⟩

theorem State.traceNorm_eq (h : State A) : A.traceNorm = 1 := by
  rw [h.1.traceNorm_eq, RCLike.re_to_complex,h.re]

theorem State.le_one (h : State A) : A ≤ 1 := by
  simpa only [one_smul] using (h.1.opNorm_le_iff_le_smul_one zero_le_one).mp
    ((opNorm_le_traceNorm A).trans_eq h.traceNorm_eq)

theorem entropy_eq_sum {U : Matrix ι ι ℂ} {a : ι → ℝ} (d : A.IsDiagonalization U a) :
    entropy A = ∑ i, negMulLog (a i) := by
  unfold entropy
  rw [← RCLike.re_to_complex, (d.mul (d.cfc Real.log)).re_trace_eq,← Finset.sum_neg_distrib]
  simp only [negMulLog_def,neg_mul]

theorem State.entropy_nonneg (h : State A) : 0 ≤ entropy A := by
  have d := h.1.isHermitian.isDiagonalization
  have pos := d.posSemidef_iff.mp h.1
  have s := d.re_trace_eq
  rw [RCLike.re_to_complex,h.re] at s
  rw [entropy_eq_sum d]
  refine Finset.sum_nonneg fun i hi => negMulLog_nonneg (pos i) ?_
  exact (Finset.single_le_sum (fun j _ => pos j) hi).trans_eq s.symm

omit [DecidableEq ι] in
theorem negMulLog_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x ≤ y - x - x * log y := by
  rcases hx.eq_or_lt with h|p
  · subst x
    simpa using hy.le
  have l := log_le_sub_one_of_pos (div_pos hy p)
  rw [log_div hy.ne' p.ne'] at l
  have m := mul_le_mul_of_nonneg_left l p.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ p.ne'] at m
  unfold negMulLog
  linarith only [m]

theorem State.entropy_le (h : State A) : entropy A ≤ log (Fintype.card ι) := by
  have d := h.1.isHermitian.isDiagonalization
  have pos := d.posSemidef_iff.mp h.1
  have s := d.re_trace_eq
  rw [RCLike.re_to_complex,h.re] at s
  rw [entropy_eq_sum d]
  refine (Finset.sum_le_sum fun i _ => negMulLog_tangent (pos i) (inv_pos.mpr h.card_pos)).trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← s,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ h.card_pos.ne',log_inv]
  linarith

theorem rel_nonneg (ha : State A) (hb : State B) (hs : supported A B) : 0 ≤ rel A B := by
  obtain ⟨f,fi,fv,fm⟩ := representation ha.1 hb.1 hs
  rw [← fv]
  have h : ∀ u ∈ Ioo (0:ℝ) 1, (0:ℝ) ≤ f u := by
    intro u hu
    have m := (fm u hu).2 (Set.mem_range_self (1 : Matrix ι ι ℂ))
    unfold test at m
    simp only [conjTranspose_one,Matrix.mul_one,ha.re,hb.re] at m
    exact nonneg_of_mul_nonneg_right (by linarith only [m]) (sub_pos.mpr hu.2)
  simpa using intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_const (c:=(0:ℝ))) fi h

theorem rel_eq (A B : Matrix ι ι ℂ) :
    rel A B = -entropy A - (trace (A * cfc Real.log B)).re := by
  rw [rel,entropy,Matrix.mul_sub,trace_sub,Complex.sub_re,neg_neg]

/-- Zero-mass terms cause no difficulty. Support inclusion at every
positive-mass term is established separately by `supported_avg`. -/
theorem info_eq (T : Z → Matrix ι ι ℂ) :
    info μ T = μ.ex (fun z => rel (T z) (avg μ T)) := by
  simp only [info,rel_eq,Law.ex_sub,Law.ex_neg,← avg_trace_mul]
  unfold entropy
  ring

theorem info_nonneg (h : ∀ z, State (T z)) : 0 ≤ info μ T := by
  rw [info_eq]
  exact μ.const_le_ex_support fun z hz => rel_nonneg (h z) (State.avg μ h)
    (supported_avg μ h (Law.mass_pos hz))

theorem info_channel [DecidableEq κ] (hk : ∑ j, (K j)ᴴ * K j = 1) (h : ∀ z, State (T z)) :
    info μ (fun z => channel K (T z)) ≤ info μ T := by
  rw [info_eq,info_eq,← channel_avg]
  apply μ.ex_mono_support
  intro z hz
  exact (processing (h z).1 (State.avg μ h).1 (supported_avg μ h (Law.mass_pos hz)) K hk).2

end BabaiDiameter.LogLog.Quantum
