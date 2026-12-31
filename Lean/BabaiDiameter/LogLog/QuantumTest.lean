import BabaiDiameter.LogLog.QuantumState
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A linear perturbation of the identity in the variational formula gives
the two binary tests, with no restriction on the event probabilities. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Set MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B T : Matrix ι ι ℂ}

private theorem test_line (ha : State A) (hb : State B) (ht : T.IsHermitian) (u t : ℝ) :
    test u A B (1 + t • T) =
      1 + 2 * t * (1-u) * ((trace (A*T)).re - (trace (B*T)).re) -
        t^2 * ((1-u) * (trace (B*(T*T))).re + u * (trace (A*(T*T))).re) := by
  have star : (1 + t • T)ᴴ = 1 + t • T := (isHermitian_one.add (ht.real_smul t)).eq
  unfold test
  rw [star]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,ha.re,hb.re]
  ring

/-- A common second moment bound suffices. Its value can be an event
probability, which is useful when the event is rare. -/
theorem second_moment (ha : State A) (hb : State B) (s : supported A B) (ht : T.IsHermitian)
    {D : ℝ} (xa : (trace (A*(T*T))).re ≤ D) (xb : (trace (B*(T*T))).re ≤ D) (d : ℝ) :
    2*d*((trace (A*T)).re - (trace (B*T)).re) - d^2*D ≤ 2*rel A B := by
  obtain ⟨f,fi,fv,fm⟩ := representation ha.1 hb.1 s
  let c := 2*d*((trace (A*T)).re - (trace (B*T)).re) - d^2*D
  have point (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : (1-u)*c ≤ f u := by
    have m := (fm u hu).2 (Set.mem_range_self (1 + ((1-u)*d) • T))
    rw [test_line ha hb ht,ha.re] at m
    have v : (1-u)*(trace (B*(T*T))).re + u*(trace (A*(T*T))).re ≤ D := by
      linarith only [mul_le_mul_of_nonneg_left xa hu.1.le,
        mul_le_mul_of_nonneg_left xb (sub_nonneg.mpr hu.2.le)]
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hu.2)).mp
    unfold c
    linarith only [m,mul_le_mul_of_nonneg_left v (sq_nonneg ((1-u)*d))]
  have idInt : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have ct : IntervalIntegrable (fun u : ℝ => (1-u)*c) volume 0 1 :=
    ((intervalIntegrable_const (c:=(1:ℝ))).sub idInt).mul_const _
  have cmp := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ct fi point
  rw [fv,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const idInt,integral_id,integral_one] at cmp
  change c ≤ 2 * rel A B
  linarith only [cmp]

omit [DecidableEq ι] in
theorem trace_real (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ‖trace (A*B)‖ = |(trace (A*B)).re| := by
  apply Eq.symm
  apply Complex.abs_re_eq_norm.mpr
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,ha.eq,hb.eq,trace_mul_comm]

omit [DecidableEq ι] in
theorem fair (ha : State A) (hb : State B) :
    State ((1/2:ℝ) • (A+B)) ∧
    supported A ((1/2:ℝ) • (A+B)) ∧ supported B ((1/2:ℝ) • (A+B)) := by
  have common (v : ι → ℂ) (h : ((1/2:ℝ) • (A+B)) *ᵥ v = 0) :
      A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
    rw [Matrix.smul_mulVec,smul_eq_zero] at h
    have k := h.resolve_left (by norm_num)
    have z : star v ⬝ᵥ (A+B) *ᵥ v = 0 := by rw [k,dotProduct_zero]
    rwa [Matrix.add_mulVec,dotProduct_add,add_eq_zero_iff_of_nonneg (ha.1.dotProduct_mulVec_nonneg v)
      (hb.1.dotProduct_mulVec_nonneg v),ha.1.dotProduct_mulVec_zero_iff,
      hb.1.dotProduct_mulVec_zero_iff] at z
  refine ⟨⟨(ha.1.add hb.1).smul (by norm_num),?_⟩,
    fun v h => (common v h).1,fun v h => (common v h).2⟩
  rw [trace_smul,trace_add,ha.2,hb.2,Complex.real_smul]
  norm_num

theorem fair_info (A B : Matrix ι ι ℂ) :
    entropy ((1/2:ℝ) • (A+B)) - (entropy A + entropy B)/2 =
      (rel A ((1/2:ℝ) • (A+B)) + rel B ((1/2:ℝ) • (A+B)))/2 := by
  rw [rel_eq,rel_eq,entropy, Matrix.smul_mul,Matrix.add_mul,
    trace_smul,trace_add,Complex.smul_re,Complex.add_re,smul_eq_mul]
  ring

end BabaiDiameter.LogLog.Quantum
