import BabaiDiameter.LogLog.BridgeQuantile

/-! Integrating a positive log-concave function along Gaussian directions. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

structure Bump (f : E d → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  le : ∀ x, f x ≤ 1
  mix : ∀ (x y) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (f x)^a * (f y)^b ≤ f (a • x + b • y)

private def pdf := gaussianPDFReal 0 1

private theorem pdf_pos (x : ℝ) : 0 < pdf x := gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem pdf_cont : Continuous pdf := by
  unfold pdf
  rw [gaussianPDFReal_def]
  fun_prop

private theorem pdf_mix (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1) :
    pdf x ^ a * pdf y ^ b ≤ pdf (a*x+b*y) := by
  have formula (z) : log (pdf z) = log (√(2*π))⁻¹ - z^2/2 := by
    unfold pdf
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    rw [log_mul (by positivity) (by positivity),log_exp]
    ring
  rw [← log_le_log_iff (mul_pos (rpow_pos_of_pos (pdf_pos x) _) (rpow_pos_of_pos (pdf_pos y) _))
    (pdf_pos _),log_mul (rpow_pos_of_pos (pdf_pos x) _).ne' (rpow_pos_of_pos (pdf_pos y) _).ne',
    log_rpow (pdf_pos x),log_rpow (pdf_pos y),formula,formula,formula]
  have s := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  rw [show b = 1-a by linarith] at s ⊢
  linarith only [s]

theorem Bump.norm_bound {f : E d → ℝ} (h : Bump f) (x) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (h.pos x)]
  exact h.le x

theorem Bump.int {f : E d → ℝ} (h : Bump f) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {X : α → E d} (m : Measurable X) :
    Integrable (fun x => f (X x)) μ :=
  (integrable_const (1:ℝ)).mono' (h.cont.measurable.comp m).aestronglyMeasurable
    (Eventually.of_forall fun _ => h.norm_bound _)

theorem Bump.direction {f : E d → ℝ} (h : Bump f) (v : E d) :
    Bump (fun x => ∫ t, f (x + t • v) ∂gaussianReal 0 1) := by
  let g := fun (x : E d) (t : ℝ) => pdf t * f (x + t • v)
  have c (x) : Continuous (g x) := pdf_cont.mul (h.cont.comp (by fun_prop))
  have p (x t) : 0 < g x t := mul_pos (pdf_pos _) (h.pos _)
  have i (x) : Integrable (g x) := by
    apply (integrable_gaussianPDFReal 0 1).mono' (c x).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_of_pos (p x t)]
    exact mul_le_of_le_one_right (pdf_pos t).le (h.le _)
  have e (x) : (∫ t, f (x + t • v) ∂gaussianReal 0 1) = ∫ t, g x t :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  refine ⟨?_,?_,?_,?_⟩
  · apply continuous_of_dominated (bound:=fun _ => (1:ℝ)) _ _ (integrable_const _) _
    · exact fun _ => (h.cont.comp (by fun_prop)).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => h.norm_bound _
    · exact Eventually.of_forall fun t => h.cont.comp (by fun_prop)
  · intro x
    rw [e]
    exact integral_pos_of_integrable_nonneg_ne_zero (c x) (i x)
      (fun _ => (p _ _).le) (p x 0).ne'
  · intro x
    convert integral_mono (h.int (μ:=gaussianReal 0 1)
      (X:=fun t => x + t • v) (by fun_prop)) (integrable_const (1:ℝ))
      (fun t => h.le _) using 1
    simp
  · intro x y a b ha hb sum
    rw [e,e,e]
    apply line_marginal (c x) (c y) (p x) (p y) (fun _ => (p _ _).le)
      (i _) (i _) (i _) ha hb sum
    intro r s
    have z := h.mix (x+r • v) (y+s • v) ha hb sum
    rw [show a • (x+r • v) + b • (y+s • v) = (a • x+b • y)+(a*r+b*s) • v by module] at z
    dsimp only [g]
    rw [mul_rpow (pdf_pos _).le (h.pos _).le,mul_rpow (pdf_pos _).le (h.pos _).le,
      mul_mul_mul_comm]
    exact mul_le_mul (pdf_mix r s ha hb sum) z
      (mul_nonneg (rpow_nonneg (h.pos _).le _) (rpow_nonneg (h.pos _).le _)) (pdf_pos _).le

theorem Bump.directions {f : E d → ℝ} (h : Bump f) {n : ℕ} (v : Fin n → E d) :
    Bump (fun x => ∫ t, f (x + ∑ i, t i • v i)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let μ := fun _ : Fin (n+1) => gaussianReal 0 1
    let ν := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let g := fun x => ∫ t, f (x + ∑ i : Fin n, t i • v i.succ) ∂ν
    have hg : Bump g := ih (fun i => v i.succ)
    convert hg.direction (v 0) using 1
    ext x
    change (∫ t, f (x + ∑ i, t i • v i) ∂Measure.pi μ) = _
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.sum_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
      Fin.zero_succAbove,cast_eq,Fin.cons_zero,← add_assoc]
    rw [integral_prod]
    exact h.int (by fun_prop)

theorem Bump.gaussian {f : E d → ℝ} (h : Bump f) (r : ℝ) :
    Bump (fun x => ∫ t, f (x + r • t) ∂stdGaussian (E d)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  convert h.directions (fun i => r • e i) using 1
  ext x
  rw [stdGaussian_eq_map_pi_orthonormalBasis e,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by exact (h.cont.comp (by fun_prop)).aestronglyMeasurable)]
  simp_rw [Finset.smul_sum,smul_comm r]

end BabaiDiameter.LogLog.Bridge
